# 全部尺度的三个真实范数无法构成近等差数列

取 $\sqrt2$ 原表中三条不同的完全既约孤立内点行。第 $j$ 行的分母为 $Q_j=10^{E_j}-10^{i_j}$，滞后为 $d_j=E_j-i_j=q_jt_j>0$，分子为最近整数 $P_j$，绝对范数为 $\ell_j=|P_j^2-2Q_j^2|$。允许三行来自不同尺度、不同素数步长，范数也允许为合数。

**定理。** 固定 $0<\varepsilon<1/4$。令 $X=\max_j\ell_j$。对于所有充分大的 $X$ 及上述全表中的任意三行，均有

$$
                    |\ell_1+\ell_2-2\ell_3|>X^{1-\varepsilon}.       \tag{1}
$$

尤其在实际素数范数集中，三个不同的大元素不能构成等差数列。式 (1) 不预设最小范数的量级。

**先处理小范数。** 反设左端至多 $X^{1-\varepsilon}$。若 $\ell_3<X$，外端两数之和至少为 $X$，故总有 $\ell_3\ge X/3$。取三项共同截断定理给出的 $0<\rho<\varepsilon$。如果有一项小于 $X^{1-\rho}$，它只能是外端项。不妨设为 $\ell_1$。则 $|\ell_2-2\ell_3|\le X^{1-\varepsilon}+X^{1-\rho}<X^{1-\rho/2}$，剩下两行中仍有一行的范数等于 $X$。这与全部高度的二行加权分离定理矛盾，该定理可取误差参数 $\rho/2$ 及固定权 $1,2$。[二行全高度分离，式 (8)](prime-window-cross-scale-primes.md) · [共同截断定理](prime-window-truncated-moments.md)

**在一个十进制多项式中比较系数。** 此后所有 $\ell_j\in[X^{1-\rho},X]$。记 $\sigma_j=\operatorname{sgn}(P_j^2-2Q_j^2)$，$c_1=\sigma_1,c_2=\sigma_2,c_3=-2\sigma_3$。共同截断定理给 $h_j\in\{0,1\}$ 与一个公共整数 $I$，使 $10^IM_j=10^{E_j}-h_j10^{i_j}$ 且 $\sum_j c_jM_j Q_j=0$。所以

$$
 P(T)=\sum_{j=1}^3 c_j(T^{E_j}-h_jT^{i_j})(T^{E_j}-T^{i_j})
        \quad\text{满足}\quad P(10)=0.                               \tag{2}
$$

每个行多项式至多在 $2E_j,E_j+i_j,2i_j$ 处有系数，分别为 $1,-(1+h_j),h_j$。三种次数严格递减。因 $\sum|c_j|=4$，$P$ 的每个系数绝对值至多 8。若有非零系数，取最小的这样一个次数 $n$，则 $10^{-n}P(10)\bmod10$ 是该非零系数的剩余类，与 (2) 矛盾。因而 $P$ 的所有系数均为零。

令 $Y=\log_{10}X$。各行的内点误差与参数范围给 $\log_{10}\ell_j=E_j-k_j+O(1)$、$k_j=O(\log E_j)$ 和 $d_j\gg E_j^{2/5}$。因 $X^{1-\rho}\le\ell_j\le X$ 及 $\ell_3\ge X/3$，一致地有

$$
 (1-\rho)Y-O(1)\le E_j\le Y+O(\log Y),\qquad E_3=Y+O(\log Y).
$$

故每行的混合次数 $E_j+i_j=2E_j-d_j$ 都严格小于 $2E_3$。在 $T^{2E_3}$ 的系数中，中项贡献模长 2，其余每行只有在 $E_j=E_3$ 时才贡献模长 1。该系数为零，因此必须 $E_1=E_2=E_3=E$。这一比较允许任意范数符号。[实际范数高度与滞后大小](prime-window-cross-scale-primes.md)

端点 $E$ 相同时，两条行若有相同起点，便有同一 $Q,P$。内点误差的半开尺度带唯一确定 $k$，而同一尺度的滞后至多含一个候选素数因子，因此它们是同一物理行。故 $i_1,i_2,i_3$ 两两不同。设 $i_a=\max i_j$。次数 $E+i_a$ 只有第 $a$ 行的混合项能够贡献，因为 $2i_j\le2i_a<E+i_a<2E$，其余两行的混合次数也更小。该系数是非零整数 $-c_a(1+h_a)$，与所有系数为零矛盾，证明 (1)。

[Lean 模块](Formal/DecimalBlocks/PrimeWindowGlobalProgressions.lean)核验带符号系数的十进制判定、行多项式的系数和求值、权重 2 强制三个最高端点重合，以及公共端点下次高次数的系数。共同截断和二行渐近分离引用上述两份证明。三项排除给出跨尺度的加性约束；原素数行即使没有近等差三元组，也可能在每组出现很多次。

**已穷举尺度中的实际间距。** 重新从 $\sqrt2$ 的整数平方根计算前 $10^8+30$ 位，合并 $k=4,5,6,7,8$ 的全部 385 条完全既约孤立行，逐行按 $E-k$ 排序。最小相邻差为 124，出现在 $(k,i,d)=(4,5977,41),(5,6070,73)$ 之间，中心分别为 6014 和 6138。第二小相邻差为 135。因内点行有 $10^{E-k}/5<\ell<4\cdot10^{E-k}$，这 385 个实际范数中任意两个的大小比都超过 $10^{122}$。这里同时包含已证合数与尚未判定的范数。这五个尺度没有产生可用来测试同量级范数间细间距的一对样本。[逐行枚举程序](prime_stride_counts.py) · [素性证书的独立统计](prime-window-factor-certificates.md)

可复算最小两档差值。

```python
from prime_stride_counts import certified_sqrt2, summarize

digits = certified_sqrt2(10**8 + 30)
rows = sorted((i + d - k, k, i, d) for k in range(4, 9)
              for i, d, _, _ in summarize(k, digits))
print(len(rows), sorted((b[0] - a[0], a, b) for a, b in zip(rows, rows[1:]))[:2])
```
