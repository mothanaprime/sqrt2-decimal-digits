# 任意数字块在临界倍数族中的命中位置

固定整数进制 $b\ge2$、正长度 $k$、一个 $k$ 位词 $w$（允许前导零）。若某个 $mx,\ 1\le m\le M$ 的第 $n$ 位是 $w$ 的起点，就将 $n$ 计作一次命中。令 $H_{x,w,M}(N)$ 为前 $N$ 个起点中的命中个数，同一位置只计一次。令 $M(w)$ 为对每个正无理数至少有一个倍数无穷次命中的最小 $M$。

**结论。** 取 $M=M(w)$，或任意更大的 $M$。对每个正实代数无理数 $x$ 和每个 $\varepsilon>0$，所有足够大的 $(N,(1+\varepsilon)N]$ 都有一次命中。更定量地，对足够大的 $N$，
$$
 H_{x,w,M}(N)\ \gg_{x,b,w,M}\
 \frac{(\log N)^{3/2}}{\sqrt{\log\log N}}.
$$
若要从 $N=1$ 起给出显式保证，下面提供从有限图和 $x$ 的最小多项式计算整数 $C,D$ 的方法，使 $(N,CN+D]$ 一定有命中。具体例子是 $b=10,\ w=77,\ M=493,\ x=\sqrt2$，可以取 $C=32,\ D=224$。每个窗口中的倍数可以不同。命中指词的起点，读完整个词还需再读 $k-1$ 位。

## 为什么非周期行为一定在有限图里表现为分支

设 $T(y)=\{by\}$，令 $v\in\{0,\ldots,b^k-1\}$ 为词 $w$ 的数值。若 $y=\{b^{n-1}x\}$，该位置对倍数 $m$ 命中的条件是 $\{my\}\in[v/b^k,(v+1)/b^k)$。在单位区间删去前 $M$ 个倍数的这些命中区间。剩余区间给出“安全”状态，端点全是有理数。对无理 $x$ 可以忽略所有有理端点。

要得到与真实轨道等价的图，将所有端点和 $j/b$（$0\le j\le b$）在 $T$ 下的全部向前像也加入分割。每个有理数的轨道最终循环，分割仍是有限的。每个安全区间 $I$ 上的首位数字固定，$T$ 在其上仿射递增。若 $T(I)$ 与安全区间 $J$ 的内部相交，则整个 $J$ 都包含在 $T(I)$ 中，画边 $I\to J$。

若所有有向循环所在的强连通分量内部都是一个简单环，每条无限路径的尾部都在某个环上，数字最终周期。反之，一个分量内部若有分支，从分支点出发可选两条不同首边，再分别返回原点（取第一次返回）。任意无限二元选择都给出不同无限路径。每条有限路径对应非空开区间，因为每一步都能取完整的逆支；长度为 $\ell$ 个状态的区间直径至多 $b^{1-\ell}$，其嵌套闭包决定一个点。固定长度的不同路径对应互不相交的开区间，所以同一个点至多出现在两个闭包中。故至多两条无限路径可决定同一个点。不可数条路径中有路径决定无理点，它的迭代不会落在有理端点上，真实轨道的全部位置都在安全区间内。这给出无理反例。

因此，$M$ 有所需通用性质，当且仅当上述精细图的循环分量都是简单环。[有理区间程序](block_graph.py)同时实现粗图与精细图：默认粗图可能引入额外路径，但无分支时足以证明上界；加上 `--exact` 后追踪安全区间端点的向前像，分支也能证明反例。`--threshold` 自动用精细图二分搜索。下文 77 的位置界专门使用已足够的粗图，便于复算具体常数。一般判定、搜索上界和两位词总表见[任意有限词的临界值](general-blocks.md)。

## 无命中段由有限个周期片段组成

在一段未命中的起点中，原数 $x$ 的对应数字标记沿图形成路径。把每个强连通分量压成一个点，所得图无有向环。因此一条路径按顺序经过互不重复的分量。在简单循环分量内，连续标记是某个周期词的有限前缀，周期整除环长。在不含环的单点分量内，只出现一个数字。令 $J$ 为所有分量数，任一未命中段因此至多分成 $J$ 个这样的片段，且可用的周期和相位均来自有限集合。

## 可计算的全范围线性界

设 $x$ 的不可约整数最小多项式为 $f$，次数为 $d\ge2$。取整数 $L\ge1$ 使 $|f'(u)|\le L$ 对 $\lfloor x\rfloor\le u\le\lfloor x\rfloor+1$ 成立，例如逐项取绝对值上界。若第 $t+1$ 位开始连续 $\ell$ 位遵循周期模板，把此前的 $t$ 位保留，并让模板无限重复，得到有理数 $u$。设纯周期小数的最简分母为 $Q$，则 $u$ 的最简分母整除 $b^tQ$。纯 0 和纯 $b-1$ 均取 $Q=1$。不可约性及中值定理给出
$$
 b^{-t-\ell}\ \ge |x-u|\ \ge\ \frac{1}{L\,(b^tQ)^d}.
$$
所以经过此片段后，读到的位置至多是 $dt+\lfloor\log_b(LQ^d)\rfloor$。分母 $Q$ 可从周期的数字串 $a$ 算为 $(b^p-1)/\gcd(a,b^p-1)$，其中 $p$ 为环长，循环移位保持这个分母。对于不含环的单点，位置至多增加 1。

沿分量无环图取最大值即可。初始允许从任一分量之前的位置 $N$ 出发。每经过非循环单点执行 $t\mapsto t+1$，每经过循环分量执行 $t\mapsto dt+\lfloor\log_b(LQ^d)\rfloor$。有限条路径给出有限多个仿射上界，取其斜率与截距各自最大值 $C,D_0$。于是 $(N,CN+D_0+1]$ 中必有命中。所有对数取整都可以用整数幂比较计算。

对 $w=77,M=493$，[区间程序](block_graph.py)的粗图有 1152 个区间和 676 个强连通分量，含环的有 80 个，任一路径至多经过 5 个含环分量。取 $f(X)=X^2-2,L=4$，上述递推得到下表（终点数位本身包含在未命中段内）。

| 经过循环分量数 $h$ | 0 | 1 | 2 | 3 | 4 | 5 |
|---|---:|---:|---:|---:|---:|---:|
| 未命中段终点上界 $2^hN+D_h$ 中的 $D_h$ | 6 | 13 | 30 | 62 | 127 | 223 |

用以下命令可在项目目录复算最后一行。

~~~sh
python3 -B - <<'PY'
from fractions import Fraction
from functools import lru_cache
from block_graph import safe_intervals, transition_graph, strongly_connected_components

intervals = safe_intervals("77", 493)
graph = transition_graph(intervals)
components = list(strongly_connected_components(graph))
owner = {u: i for i, component in enumerate(components) for u in component}
previous = [set() for component in components]
for u, successors in graph.items():
    for v in successors:
        if owner[u] != owner[v]:
            previous[owner[v]].add(owner[u])

denominators = []
for component in components:
    start = min(component)
    if not graph[start] & component:
        denominators.append(None)
        continue
    u, word = start, 0
    for _ in range(len(component)):
        word = 10 * word + int(10 * intervals[u][0])
        u, = graph[u] & component
    assert u == start
    denominators.append(Fraction(word, 10**len(component) - 1).denominator)

@lru_cache(None)
def bounds(i):
    before = {0: 0}
    for j in previous[i]:
        for h, offset in bounds(j).items():
            before[h] = max(before.get(h, 0), offset)
    q = denominators[i]
    if q is None:
        return {h: offset + 1 for h, offset in before.items()}
    cost = len(str(4 * q * q)) - 1
    return {h + 1: 2 * offset + cost for h, offset in before.items()}

result = {}
for i in range(len(components)):
    for h, offset in bounds(i).items():
        result[h] = max(result.get(h, 0), offset)
print(sorted(result.items()))
PY
~~~

## 任意相对长度的窗口

在每个固定模板内，从第 $t+1$ 位起连续匹配的长度是 $o(t)$。否则存在 $\delta>0$，使上面构造的 $u$ 对任意大的 $t$ 满足 $|x-u|\le b^{-(1+\delta)t}$。它的最简分母 $D$ 整除 $b^tQ$，只含有限个可能的素因子。因此最终有 $|x-u|<D^{-1-\delta/2}$。不同有理逼近必有无穷多个，这与 Ridout 的有限性定理矛盾。模板及相位只有有限个，可同时应用此结论。每一未命中段由至多 $J$ 个片段组成，第一段从 $N+1$ 开始时长度 $o(N)$，后一段的起始位置仍是 $N+o(N)$。有限次迭代说明未命中段的总长度也是 $o(N)$。[Ridout 原论文](https://doi.org/10.1112/S0025579300001182)

## 命中总数下界

令 $P$ 为所有循环分量环长的最小公倍数，没有环时取 $P=1$。记 $a_n$ 为 $x$ 的第 $n$ 位。在前 $N+P+1$ 个位置观察到 $H=H_{x,w,M}(N+P+1)$ 次命中，那么数字串可分为至多 $J(H+1)+H$ 个片段：每个命中单独占一块，未命中段按分量切开。每个片段在相距 $P$ 的两位置同时落在其中时，数字相同。因此
$$
 \#\{1\le j\le N+1:a_{j+P}\ne a_j\}
 \le P(J+1)(H+1).
$$
这是因为跨越一个片段边界的起点至多有 $P$ 个。

令 $z=(b^P-1)x$。若 $a_{j+P}=a_j$ 在一段连续位置同时成立，$b^Px$ 和 $x$ 在该段数字完全相同。若共同段从 $t+1$ 起、长 $\ell$，则 $\{b^{t+P}x\}-\{b^t x\}$ 的绝对值小于 $b^{-\ell}$。故 $\{b^tz\}$ 的前 $\ell$ 位或全是 0，或全是 $b-1$。所以 $z$ 在前 $N$ 个相邻对里的改变次数 $C_z(N)$ 满足
$$
 C_z(N) \le 2P(J+1)(H+1).
$$
每次改变的两端至少有一个位置满足 $a_{j+P}\ne a_j$，故上式的因子 2 已足够。

$z$ 仍是代数无理数。Bugeaud–Evertse 的定理 3.1 给出 $C_z(N)\gg(\log N)^{3/2}/\sqrt{\log\log N}$。由于 $P$ 固定，平移 $N$ 即得到开头对 $H_{x,w,M}(N)$ 的下界。进一步，至少一个固定的 $m\le M$ 在无穷多个 $N$ 上也达到这个数量级，理由是每个命中都可以分配给一个见证倍数，再在有限集合中取无穷子列。这个推论未指定哪一个倍数。[定理 3.1 全文](https://doi.org/10.4064/aa133-3-3) · [期刊原文](https://doi.org/10.4064/aa133-3-3)
