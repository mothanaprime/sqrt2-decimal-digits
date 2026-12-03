# 101 个有理平移在典型晚窗口中各能保证多少个 7？

取任意固定实代数无理数 $x$。将 $x+k/101$（$0\le k<101$）的小数位从头每四位分一块。固定 $\delta>0$、$0<\gamma<1/2$。在自然密度一的二进区间编号 $m$ 上，对**每个** $2^m\le J<2^{m+1}$，考察第 $J+1$ 至 $J+\lfloor\delta J\rfloor$ 块：

1. 将 101 行中数字 7 的出现次数从高到低排序，第 32 项超过 $m^\gamma$。
2. 取 $S=\{2,7,20,31,39,46,59,66,85,94\}$。对每个模 101 的 $r$，只看 $k\in S-r$ 的十行，其中至少一行有 7 的不同四位块数超过 $m^\gamma$。特别地，$r=2$ 时，这十行的平移分子是 $0,5,18,29,37,44,57,64,83,92$，其中第一行是原数。

同一批尺度对上述两项及全部 $r$ 有效，前 32 名允许逐窗改变。截至 $M$ 的例外编号只有 $O_{x,\delta,\gamma}(M^{2\gamma}\log^2(2M))$ 个。这里控制的是从第 $J+1$ 块开始、块数为 $\lfloor\delta J\rfloor$ 的窗口，平方根在**整前缀**上的第 32 大次数另有 $\gg\sqrt{N}$ 下界。第一项单靠无理性恰好能保证 32 行无穷见 7；其中是否包括第零行仍开放。[101 行的有限图与锐例](hundred-one-recurrent-branches.md) · [预定十行的状态图](hundred-one-sparse-branches.md) · [整前缀平方下界](unit-hundred-one-forcing.md)

**可手算的整前缀对照。** 对 $x=\sqrt2$、$r=2$，记前 $N$ 块的十行命中块数为 $H$。[平方展开的逐项估计](hundred-one-sparse-branches.md)给出 $8N\le 27(4H+5)^2+5$。例如取 $N=10^{12}$ 即得 $H\ge136082$，无须读取这四万亿位。以下晚窗命题还容许指定起点。[十行图与有限下界的 Lean 核验](Formal/DecimalBlocks/HundredOneLateWindows.lean)

**从稀少的 7 得到真数的一个长周期段。** 令 $B=10^4$，$y=\{101x\}$。暂取实数 $R\ge1$，假设第一项的第 32 名至多 $R$。移去至少有一个前 31 名以外的行出现 7 的块，共 $H\le70R$ 块；留下至多 $H+1$ 个连续段。31 行预算的带标签图在每个这样的段中至多换两次四位输入词，故每段分成至多三个常值段。若第二项的组内命中块至多 $R$，用十行图移去这些块；每个剩余段有至多五条非自环边。删除这些边至多留下六个连续自环段，每个顶点至多一个自环标签。因此这两种假设都会使 $y$ 的同一窗口里出现一段连续相同的四位块，长度 $h\ge c_\delta J/(R+1)$，除非 $J\ll_\delta R+1$。十行图的基点是 $x-r/101$，而 $\{101(x-r/101)\}=y$，故不用按 $r$ 更换被估计的数。

若这一段自第 $s+1$ 块开始，则 $J\le s\le(1+\delta)J$。将其与无限重复该块的有理小数比较，得到
$$ \|10^{4s}\xi\|\le (B-1)10^{-4h},\qquad \xi=(B-1)101x. $$
$\xi$ 为固定代数无理数，与所重复的词、所选十行和窗口排名无关。

**例外窗的数量。** 取充分小的固定 $c'_{\delta}>0$，设 $d=\lfloor c'_{\delta}2^m/(R+1)\rfloor$。除去 $2^m\ll_\delta R+1$ 的 $O_\delta(\log(2R))$ 个编号后，有 $d\ge1$、$d\le s$、$(B-1)10^{-4h}\le10^{-2d}$。把上式写成
$$ \|10^d 10^{4s-d}\xi\|\le10^{-2d},\qquad 4s-d\ll_\delta(R+1)d .$$
在[定量 Ridout 区间估计 (3)](lag-ridout-annuli.md)中取 $\beta=2$、$\eta=1/2$、有理目标 0、分母 1、乘数 $10^d$。这样的 $d$ 只占 $O_{x,\delta}(R^2\log^2(2R))$ 个二进窗。对固定 $R$，$d\asymp_\delta2^m/(R+1)$，故一个 $d$ 的二进窗只对应 $O_\delta(1)$ 个原编号 $m$。最后对 $m\le M$ 统一取 $R=M^\gamma$；若有任一违反所述 $m^\gamma$ 下界的晚窗，就已计入这些例外。参数区间定理来自 Evertse–Ferretti；有限图结果分别由 2,700 个状态的完整遍历与十行图的两种逐边构造核验。本应用采用上述书面归约。[区间定理原文](https://annals.math.princeton.edu/2013/177-2/p04)

## 对哪些代数数，包含原数的十行有整前缀的幂次下界？

设 $x$ 是次数 $e\ge2$ 的任一实代数无理数。取 $101x$ 的本原整系数最小多项式 $g$，令 $t$ 为其在 $\mathbb F_{101}$ 上约化后的次数。本原性保证约化多项式非零，故 $0\le t\le e$。对每个满足 $g(r)\not\equiv0\pmod {101}$ 的余类 $r$，上述十行 $x+(a-r)/101$（$a\in S$）的前 $N$ 个四位块的命中数满足
$$
                         H_r(N)+1\gg_x N^{1/e}.                 \tag{1}
$$
有限个余类可共用同一常数。由于 $r\in S$ 时这十行包含原数，**对每个次数 $2\le e\le9$ 的实代数无理数，十个预定的含原数组中至少 $10-e$ 组满足 (1)**。所有实二次无理数因此至少有八组合格。整个判断只需求 $g$ 在十个余类处的值。例如 $x=\sqrt2$ 时 $g(Y)=Y^2-20402$，模 101 仅在 0 消失，全部十个含原数组都合格。先前对平方根得到的显式常数仍可用于这些组。

**把代数方程变成每个尺度均非整的等式。** 取 $\beta=x-r/101$。整数多项式 $g(101X+r)$ 的每个正次项系数都是 101 的倍数，因此
$$
 P_r(X)=\frac{g(101X+r)-g(r)}{101}\in\mathbb Z[X],\qquad
 P_r(\beta)=-\frac{g(r)}{101}.
$$
当 $g(r)\not\equiv0\pmod {101}$ 时，由 $B=10000\equiv1\pmod {101}$，每个 $m\ge0$ 都有 $\|B^m P_r(\beta)\|\ge1/101$。即使 $x$ 的最小多项式不是首一，以上整除关系仍然成立。

令 $I_j=\lfloor B^j\beta+1/2\rfloor$，用 $c_0=I_0$、$c_j=I_j-BI_{j-1}$ 表示 $z_N=I_N/B^N$。十行的有限图给出 $K=\#\{0\le j\le N:c_j\ne0\}\le6H_r(N)+6$。每个 $|c_j|$ 有只依赖 $x$ 的上界；有限个 $r$ 均取 $0,\ldots,100$ 中的代表。把 $P_r(z_N)$ 展开成单项 $wB^{-s}$，按出现次数计至多 $C_x(1+K)^e$ 项，且每个未合并的系数 $|w|\le C_x$。又由 $|\beta-z_N|\le B^{-N}/2$ 和有界区间上的导数估计，有 $|P_r(\beta)-P_r(z_N)|\le C_x B^{-N}$。

逐个考察 $0\le m<N$。指数 $s\le m$ 的单项乘 $B^m$ 后是整数。其余单项以 $\min(1,101|w|B^{m-s})$ 计费，近似误差以 $101 C_x B^{m-N}$ 计费；由非整数距离下界，各项费用之和至少为 1。对所有 $m$ 求和，每个单项只需支付 $\sum_{l\ge1}\min(1,101C_x B^{-l})=O_x(1)$，误差之和也是 $O_x(1)$。故 $N\ll_x (1+K)^e\ll_x(1+H_r(N))^e$。最后用非零多项式在域上至多有 $t$ 个根，得含原数的十组中至少 $10-t$ 组合格（若为负则只用平凡下界）。这一论证给出按 $x$ 的多项式事先点名平移组的办法；判断一个组内由哪个平移提供 7 仍是独立的问题。[十行状态图](hundred-one-sparse-branches.md) · [有限算术的 Lean 核验](Formal/DecimalBlocks/HundredOneLateWindows.lean)

## 六行同块见 7 时能读回原数的哪个词？

相关专题提出只看 $k=5,18,29,37,57,83$ 六行的四位块。可以把这条判据写成原数的一个精确区间。令 $z=\{10^{4t}x\}$，$t\ge0$。六行的第 $t+1$ 块均至少有一个 7，当且仅当
$$
              \frac{916647}{1010000}\le z<\frac{916658}{1010000}.
$$
因此六行一旦同时命中，原数对齐的四位**恰为 9075**。此断言适用于任意实数的下取整展开，采用半开区间也包括有穷小数的边界。

证明取 $u=\lfloor101z\rfloor$、$e=\lfloor10000\{101z\}\rfloor$。由于 $10000\equiv1\pmod {101}$，平移 $k$ 的当块四位整数为 $\lfloor(10000((u+k)\bmod101)+e)/101\rfloor$。下面的整数穷举给出全部非空交集，首位为零时同样按四位来读。

```python
has_seven = ["7" in f"{word:04d}" for word in range(10000)]
states = []
for u in range(101):
    offsets = [10000 * ((u + k) % 101) for k in (5, 18, 29, 37, 57, 83)]
    for e in range(10000):
        if all(has_seven[(offset + e) // 101] for offset in offsets):
            states.append((u, e))
assert states == [(91, e) for e in range(6647, 6658)]
```

此时 $10000u+e=\lfloor1010000z\rfloor$，得所示区间。两端乘以 $10000$ 后的整数部分均为 $9075$。对 $x=\sqrt2$，以前 $1,200,000$ 个对齐块实测，共有 15 次六行同时命中；最早在第 $327115$ 块，即原数第 $1308457$ 位开始。原数及六行依次为 **9075、9570、0857、1947、2739、4719、7293**。复算时先以整数平方根取 $Z=\lfloor101\sqrt2\,10000^{1200000}\rfloor$，按 $(u,e)\mapsto(u+e)\bmod101$ 读出全部状态；对上述首例，起始 $u=91$、共同输入块 $e=6652$。无穷次命中这段有理区间仍是关于真实 $\sqrt2$ 的开放条件。

在项目根目录运行以下代码可从两个独立整数平方根复算真实样本。辅助函数位于[已有的平方根取位程序](hundred_one_true_window.py)，依赖 `gmpy2`。Lean 还直接检验了六个输入商、十一种状态和 9075 的对应关系。[六行正命中引理](Formal/DecimalBlocks/HundredOneLateWindows.lean)

```python
from hundred_one_true_window import fractional_digits
from math import isqrt

count = 1_200_000
source = fractional_digits(2, 4 * count)
common = fractional_digits(2 * 101**2, 4 * count)
u = isqrt(2 * 101**2) % 101
positions = []
for t in range(count):
    e = int(common[4*t:4*t+4])
    original = (10000*u + e) // 101
    assert original == int(source[4*t:4*t+4])
    if u == 91 and 6647 <= e <= 6657:
        positions.append(t+1)
    u = (u+e) % 101
assert len(positions) == 15 and positions[0] == 327115
```
