"""Minimum number of labelled 7-mask streams for exact infinite decoding."""
from collections import Counter
import sys


ELEVEN = (1, 10, 19, 28, 32, 44, 53, 58, 65, 76, 87)


def collision_table():
    # A bit represents an orientation j and a right tail in [t/101,(t+1)/101).
    table = [[0]*101 for _ in range(101)]
    for j in range(4):
        for t in range(101):
            bit = 1 << (101*j+t)
            buckets = [[] for _ in range(10)]
            for label in range(101):
                digit = ((t+10**(j+1)*label)//101) % 10
                for earlier in buckets[digit]:
                    table[earlier][label] |= bit
                buckets[digit].append(label)
    return table


def ten_row_candidates():
    table = collision_table()
    # Each option is a larger label with its collision mask against the prefix.
    def extend(prefix, used, options):
        if len(prefix) == 10:
            yield prefix
            return
        stop = len(options) - (10-len(prefix)) + 1
        for i in range(stop):
            label, collisions = options[i]
            covered = used | collisions
            edges = table[label]
            remaining = []
            for other, old in options[i+1:]:
                new = edges[other]
                if old & collisions or new & (covered | old):
                    continue
                remaining.append((other, old | new))
            yield from extend(prefix+(label,), covered, remaining)
    return list(extend((0,), 0, [(r,table[0][r]) for r in range(1,101)]))


def representative(labels, rotate):
    return min(tuple(sorted((r-a)*10**j % 101 for r in labels))
               for a in labels for j in range(4 if rotate else 1))


def periodic_collision(labels):
    # An independent rational obstruction on the grid p/9999.
    words = [tuple(c=='7' for c in str(i).zfill(4)) for i in range(9999)]
    seen = set()
    for p in range(9999):
        observation = tuple(words[(p+99*r) % 9999] for r in labels)
        if observation in seen:
            return True
        seen.add(observation)
    return False


def same_mask_rows(labels, j):
    # The cell c is [c/1010, (c+1)/1010).  Bit b in row c means
    # that c and b currently give equal observations.
    shifts = [10*(10**j*r % 101) for r in labels]
    masks = [tuple(707 <= (c+t)%1010 < 808 for t in shifts)
             for c in range(1010)]
    buckets = {}
    for c, mask in enumerate(masks):
        buckets[mask] = buckets.get(mask,0) | (1 << c)
    return [buckets[mask] for mask in masks]


def reduce_pairs(labels):
    base = [same_mask_rows(labels,j) for j in range(4)]
    rows = base
    copies = sum(1 << (101*k) for k in range(10))
    while True:
        refined = []
        for j in range(4):
            following = rows[(j+1)%4]
            possible = []
            for start in range(0,1010,10):
                successors = 0
                for row in following[start:start+10]:
                    successors |= row
                # A second cell b has at least one matching successor if
                # bits 10*(b mod 101) through 10*(b mod 101)+9 meet the set.
                compact = sum(1 << r for r in range(101)
                              if (successors >> (10*r)) & 1023)
                possible.append(compact*copies)
            refined.append([row & possible[c%101] for c,row in enumerate(base[j])])
        if refined == rows:
            return rows
        rows = refined


def unequal_graph(labels):
    vertices = {}
    for j,rows in enumerate(reduce_pairs(labels)):
        for a,partners in enumerate(rows):
            partners &= ~(1 << a)
            while partners:
                b = (partners & -partners).bit_length()-1
                partners &= partners-1
                vertices[j,a,b] = []
    for (j,a,b),edges in vertices.items():
        # A common successor would let two different cells merge.
        assert a%101 != b%101
        for u in range(10*(a%101),10*(a%101)+10):
            for v in range(10*(b%101),10*(b%101)+10):
                child = ((j+1)%4,u,v)
                if child in vertices:
                    edges.append(child)
    return vertices


def components(graph):
    # Kosaraju.  Track finishing times in the forward graph, then flood
    # predecessor sets in reverse finishing order.
    back = {v:[] for v in graph}
    for v,edges in graph.items():
        for w in edges:
            back[w].append(v)
    seen = set()
    finished = []

    def visit(v):
        seen.add(v)
        for w in graph[v]:
            if w not in seen:
                visit(w)
        finished.append(v)

    sys.setrecursionlimit(max(sys.getrecursionlimit(),len(graph)+100))
    for v in graph:
        if v not in seen:
            visit(v)
    seen.clear()
    for v in reversed(finished):
        if v in seen:
            continue
        part = {v}
        todo = [v]
        seen.add(v)
        while todo:
            for w in back[todo.pop()]:
                if w not in seen:
                    seen.add(w)
                    part.add(w)
                    todo.append(w)
        yield part


def branches(graph, part, coordinate):
    return any(len({w[coordinate] for w in graph[v] if w in part}) >= 2
               for v in part)


def verify():
    graph = unequal_graph(ELEVEN)
    cycles = Counter()
    for part in components(graph):
        if len(part) == 1:
            continue  # the time coordinate always advances modulo 4
        cycles[len(part)] += 1
        for _,a,b in part:
            assert (a-b)%1010 in (1,1009)
        assert all(sum(w in part for w in graph[v]) == 1 for v in part)
    assert len(graph) == 8316 and cycles == {4:202}
    print('Eleven rows:',len(graph),'unequal pairs, cycles',dict(cycles))

    candidates = ten_row_candidates()
    translated = {representative(r,False) for r in candidates}
    classes = {representative(r,True) for r in translated}
    assert (len(candidates),len(translated),len(classes)) == (900,90,25)
    print('Ten rows:',len(candidates),'anchored,',len(translated),
          'translation classes,',len(classes),'with rotations')
    assert all(periodic_collision(r) for r in translated)
    sizes = []
    for labels in sorted(classes):
        graph = unequal_graph(labels)
        good = [len(part) for part in components(graph)
                if branches(graph,part,1) and branches(graph,part,2)]
        assert good,labels
        sizes.append(max(good))
    print('Largest component branching on both coordinates, by class:',sizes)


if __name__ == '__main__':
    verify()
