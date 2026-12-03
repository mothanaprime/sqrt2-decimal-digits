# 同一右端的私有素理想给出哪些有理根

固定真实轨道 $\sqrt2$，写 $P_n=\lfloor10^n\sqrt2\rfloor$、$W_E=P_E+10^E\sqrt2$。**同一右端 $E$ 的三条不同滞后素数行，已经能迫使它们共同满足的任意非零整二次关系具有至少 $c10^{E-k-2H}$ 的系数高度。** 另一方面，$W_E$ 自身的首一二次方程系数至多 $C10^E$。因此在 $E/H\to\infty$ 时，共同关系的最小对数高度是 $(1+o(1))E\log 10$。结论允许各行的私有乘法阶任意大。

## 一个端点元素和精确的分母

令 $N=10^k$、$H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$、$Y=H/r$。取候选素数 $Y/2<q\le Y$、$1\le t<r$、$d=qt$、$i=E-d$、$Q=10^i(10^d-1)$。只计完全既约孤立内点行，最近整数为 $p$，满足 $1/(10N)\le|p-\sqrt2Q|<1/N$。记 $z=p+Q\sqrt2$，$\ell=|p^2-2Q^2|$ 为素数，$\mathfrak l=(z)$，则 $10^{E-k-1}<\ell<3\cdot10^{E-k}$。证明中只需要 $z=0\bmod\mathfrak l$ 及相应的私有素数下界。[原行与私有理想](prime-window-private-unit-order.md)

写 $X=10^d$、$U_d=X-1$、$w=p-P_E+P_i\in\{-1,0,1\}$。定义有号整数
$$
       B_d=P_E-XP_i+Xw.
$$
$P_E-XP_i$ 恰为前缀 $P_E$ 的末 $d$ 位整数，故 $|B_d|<2X$。直接展开给出
$$
 Xz=U_dW_E+B_d,\qquad B_d-p=U_d(w-P_i).
$$
由 $\gcd(p,Q)=1$ 得 $\gcd(B_d,U_d)=1$、$\ell\nmid U_d$。所以 $W_E$ 在此私有剩余域中等于有理数 $-B_d/U_d$ 的像，且这个有理数的正分母**恰为** $10^d-1$。不同 $d$ 给出不同的有理数。此处 $W_E$ 连进位 $w$ 都不依赖。一个尺度上每个 $d$ 最多属于一个候选 $q$，因为对充分大的 $k$，所有候选素数均大于 $r$。

## 多项式在私有域里的根数

给定端点和非零 $F\in\mathbb Z[T]$，置 $m=\deg F$、$A=\max_j|[T^j]F|$。统计 $F(W_E)=0\bmod\mathfrak l$ 的行。只要
$$
              (m+1) A(2\cdot10^d)^m<\ell,                             \tag{1}
$$
就有 $F(-B_d/U_d)=0$ 在 $\mathbb Q$ 中精确成立。因为整数 $U_d^m F(-B_d/U_d)$ 被 $\ell$ 整除，而其绝对值至多为 (1) 左边。这也覆盖常数多项式。

记满足 (1) 且被 $F$ 检出的不同滞后为 $D_E(F)$。所有 $U_dT+B_d$ 都是本原一次因子，且它们的有理根互异。将 $F$ 换成本原部分后，这些一次因子的乘积在 $\mathbb Q[T]$ 中整除它。该乘积本原，由 Gauss 引理，整除在 $\mathbb Z[T]$ 中也成立。比较首项得
$$
       |D_E(F)|\le m,\qquad
       \prod_{d\in D_E(F)}(10^d-1)\ \bigm|\ |\operatorname{lc}(F)|.     \tag{2}
$$
同组分母的全部重叠也计入乘积。若 $F$ 首一，满足 (1) 的行一条也没有。已有一批实际行时，直接取对应一次因子的乘积可达到 (2) 的首项代价。[Gauss 引理的 Mathlib 表述](https://leanprover-community.github.io/mathlib4_docs/Mathlib/RingTheory/Polynomial/GaussLemma.html)

**组平均。** 允许每个 $q,E$ 事后各自选一个 $F_{q,E}$，要求 $m\le r$、$\log A\le C H$，$C$ 固定。对每个 $q$，被各自多项式检出的原行组平均为 $O_C(N^{19/20})$。事实上 $E>C'(rH+k)$ 时 (1) 一致成立。较早时刻每条滞后的既约孤立行间距至少 $k$，贡献组平均 $O_C(1+rH/k)$。对晚端，若命中 $j$ 个不同 $t$，其和至少为 $j(j+1)/2$，而 $\log(10^d-1)\gg d$。由 (2) 得 $qj^2\ll_C H$，即每端 $j=O_C(\sqrt r)$。求和后除以 $r-1$ 即得。多项式可取非单位根作目标，条件不涉及 Pell 元素在私有群中的返回。[固定滞后的原行间距](unit-window-lifts.md)

若每个 $E$ 给出的多项式对所有 $q$ 共用，(2) 在该端点的全部组上同时成立。由 $d>Y/2$，每端合计至多 $O_C(H/Y)=O_C(r)$ 条。故任意含正比例候选的集合中，至少半数 $q$ 的这类组平均至多 $O_C(kN^{3/5})$，隐常数还依赖该比例。这里用了候选素数个数 $\asymp Y/k$，并加回每组的早端预算。若素数范数改为每行指定一个至少贡献固定 $\theta>0$ 对数份额的素因子，取使 $z=0$ 的分裂根，则 $\ell\ge|\operatorname{Nm}z|^\theta>10^{\theta(E-k-1)}$。只需把早端门槛的常数改为依赖 $\theta$，两项计数均保持。这些上界计的是被所选多项式检出的行，尚缺使全部原行被检出的低高度关系。

## 两行和三行的共同关系至少要多高

任取三条共端素数行。若次数至多 2 的非零 $F$ 在三处私有域中都使 $F(W_E)=0$，则至少有一处 (1) 失效。因此
$$
             A\ \ge\ \frac{10^{E-k-1}}{3(2\cdot10^H)^2} .
$$
共同的首一式 $T^2-2P_ET+P_E^2-2\cdot10^{2E}$ 在数域内已经消去 $W_E$，而常数项的绝对值小于 $2\sqrt2\,10^E$，给出开头的上界。对过半或固定份额的素因子，左边同样至少有 $10^{\theta(E-k-1)}/[3(2\cdot10^H)^2]$ 的下界。

任取两条不同滞后、不同私有素数的共端素数行。若 $a/b$ 在两处都代表 $W_E$，且 $b$ 在两处理想都可逆，则 $\max(|a|,|b|)\gg 10^{E-k-H}$，因为两个精确有理标签不同。不妨设 $E\ge H+k+3$，$k$ 充分大。反向有一个这样的有理数高度为 $O(10^{E-k})$。令 $L=\lceil\sqrt{\ell_1\ell_2}\rceil$，对 $[0,L]^2$ 的整点，按 $a-bW_E$ 在两个剩余域里的像分桶。相减得到非零 $(a,b)$，两坐标绝对值至多 $L$，且在两处均有 $a=bW_E$。若 $b=0$，则 $\ell_1\ell_2\mid a$，矛盾。若 $\ell_1\mid b$，则 $\ell_1\mid a$。两素数之比小于 30，除以 $\ell_1$ 后的坐标绝对值至多 7，仍满足第二处同余。此处 $|a'U_{d_2}+b'B_{d_2}|<21\cdot10^H<\ell_2$，于是 $b'$ 必须是 $U_{d_2}>7$ 的非零倍数，矛盾。排除 $\ell_2\mid b$ 同理。不同素数对晚行由[范数唯一性](unit-window-lifts.md)保证。这两个高度结论直接施用于任意已有的共端行。

## 四个真实前缀的素数行上界

对 $k=5,6,7,8$，把所有候选 $d$ 的原始 $1/N$ 近返回按右端分桶。即使允许不同 $q$、不同符号且不要求既约或孤立，四个尺度都没有共右端的不同边。再对内点、完全既约且孤立的行试除。表中四个筛余数依次取 $Z=10^2,10^3,10^4,10^5$。最后一列是试除至 $10^5$ 后，整个组都没有筛余行的候选 $q$ 的数量。这里 $\ell>10^5$ 对这些尺度的内点孤立行成立，故筛出的范数必为合数。

| $k$ | 原始边 | 共端不同边对 | 既约孤立内点行 | 四个 $Z$ 的筛余行 | 已证素数行数为零的组 |
|---:|---:|---:|---:|:---|:---|
| 5 | 55 | 0 | 10 | 6，4，3，3 | 10 / 12 |
| 6 | 95 | 0 | 23 | 9，5，4，4 | 26 / 29 |
| 7 | 373 | 0 | 91 | 34，27，20，14 | 36 / 50 |
| 8 | 1162 | 0 | 258 | 108，75，65，53 | 71 / 116 |

筛余行中仍可能有合数。计算使用已由整数平方比较认证的前 100000030 位。在本原范数中奇素因子须使 2 成为平方，故 $M_Z$ 只需取 $\ell\le Z$、$\ell\equiv 1,7\pmod8$ 的素数乘积，奇偶由本原性直接判定。对各行由 $P_E,P_i$ 的模值求 $\gcd(p^2-2Q^2,M_Z)$；也可只用右端的 $P_E$ 和有号末段，复算恒等式
$$
       X^2\operatorname{Nm}z=
       U_d^2(P_E^2-2\cdot10^{2E})+2P_EU_dB_d+B_d^2.
$$
[精确圆周近邻与原行枚举](prime_stride_counts.py) · [前缀取模及分裂素数枚举](local_norm_factors.py)

两种范数表达在所有 382 条内点行上，模 $10^5$ 以内全部奇分裂素数逐项相同。以下代码在项目目录复算表中各列。省略外部缓存时，原函数自行用整数平方根生成前缀。

```python
from collections import Counter
from math import isqrt, prod
from gmpy2 import gcd, mpz
from prime_window_short_data import verified_prefix
from prime_stride_counts import close_pairs, stride_groups, summarize
from local_norm_factors import candidate_factors, norm_mod, prefix_residues

digits = verified_prefix(100000030, None)
mods = [prod((mpz(p) for p in candidate_factors(z)), start=mpz(1))
        for z in (100, 1000, 10000, 100000)]
for k in (5, 6, 7, 8):
    n, h = 10**k, isqrt(10**k)
    r, qs = stride_groups(n, h)
    lags = {q*t for q in qs for t in range(1, r)}
    ends = Counter(i+d for i, d, _, _ in close_pairs(digits, k, h) if d in lags)
    pairs = sum(v*(v-1)//2 for v in ends.values())
    rows = [x for x in summarize(k, digits) if x[0] > 0 and x[0]+x[1]+1 < n]
    residues = prefix_residues(digits, {j for i,d,_,_ in rows for j in (i,i+d)}, mods[-1])
    norms = {x: norm_mod(x, residues, mods[-1]) for x in rows}
    keeps = [[x for x, f in norms.items() if gcd(f, m) == 1] for m in mods]
    active = {x[2] for x in keeps[-1]}
    print(k, sum(ends.values()), pairs, len(rows), [len(u) for u in keeps],
          len(set(qs)-active), len(qs))
```


[Lean 检验](Formal/DecimalBlocks/PrimeWindowEndpointSieve.lean)包括有号末段恒等式、共端的范数恒等式、模根清分母与绝对值界下的有理提升、不同有理根的次数上界、本原乘积的 Gauss 整除与首项整除、共同首一二次方程。高度估计、鸽巢两行上界及渐近计数采用书面证明，有限表由整数程序核查。
