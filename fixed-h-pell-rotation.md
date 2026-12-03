# 奇 Pell 分母的单侧旋转与平衡后的双窗口

写 $Q=10^h$，$h=\lfloor n/3\rfloor$，$x=\sqrt2$，$\ell=Q-k$。题设要求 $1\le\ell<Q$、$10\nmid\ell$ 和某个 $I\ge0$ 使 $\|(10^I+\ell)x\|\le\varepsilon=27\cdot10^{-n-h}$。令 $c=1/(2\sqrt2)$。以下给出原数在放宽精度时的无条件下界，以及保留原精度的正向判据。

## 用真实的 Pell 分母得到的无穷尺度下界

| 容许误差 | 可证明的不同 $\ell$ 数目 | 尺度 |
|---|---:|---|
| $3/Q$ | $h-1$ | 每个 $h\ge2$ |
| $c(1+O(1/h))/Q$ | $h-1$ | 无穷多个 $h$ |
| $c/Q$ | $\gg\log h$ | 无穷多个 $h$ |
| $O(1/(hQ))$ | 至少一个 | 无穷多个 $h$ |

所有行都可取 $n=3h$，且保留原题严格的系数范围和末位条件。一行的好尺度不必与另一行相同。更深的题设误差在 $n=3h$ 时是 $27/Q^4$。

令 $\lambda=1+\sqrt2$，$p_j+q_j\sqrt2=\lambda^j$。奇数 $j$ 时 $q_j$ 为奇数，$|p_j-q_j\sqrt2|=\lambda^{-j}$，$q_j=(\lambda^j+\lambda^{-j})/(2\sqrt2)$。若 $10^I<q_j$ 且 $q_j-Q<10^I$，取 $\ell=q_j-10^I$。所有 $I\ge1$ 给出的 $\ell$ 互异且末位非零。相邻的奇下标解满足 $(p',q')=(3p+4q,2p+3q)$，$q'<6q$。取最大的 $q_j<Q$ 便有 $q_j>Q/6$，$1\le I<h$ 全部可用，且 $1/(p_j+q_j\sqrt2)<3/Q$。[每一尺度粗精度结论的 Lean 证明](Formal/DecimalBlocks/FixedHCoeffRotation.lean)

为了逼近锐常数，从指定的一侧令 $\log_{10}q_j$ 靠近整数。设 $\theta=2\log_{10}\lambda$。若 $\theta$ 有理，某个正十幂等于 $\lambda$ 的偶次幂，取数域范数矛盾。因此 $\theta$ 有无穷多连分数分母 $b\to\infty$。取其既约分数 $a/b$，$|\theta-a/b|<1/b^2$。任一圆周点距 $\{r\theta:0\le r<b\}$ 某点至多 $3/(2b)$，因为 $ra/b$ 遍历 $b$ 等分点而 $|r(\theta-a/b)|<1/b$。平移这组点，使 $b\le m<2b$，并加入固定常数 $\log_{10}(\lambda/(2\sqrt2))$。分别以 $+4/b$ 或 $-4/b$ 为目标，就得到奇下标 $j=2m+1\asymp b$ 以及整数 $s$，使 $\log_{10}q_j-s$ 取指定符号，绝对值在 $[2/b,6/b]$ 内（$\log_{10}(1+\lambda^{-2j})$ 是指数小的修正）。特别地 $s\asymp j$。

* 取下侧并令 $h=s$，有 $q_j=Q(1-\Theta(1/h))$，$1\le I<h$ 都合格，误差 $\lambda^{-j}=c(1+O(1/h))/Q$。
* 取上侧并令 $h=s$，有 $q_j=Q(1+\Theta(1/h))$。固定 $C$ 使 $q_j-Q<CQ/h$。每个满足 $CQ/h<10^I\le Q$ 的正下标都合格，共有 $\log_{10}h-O(1)$ 个。由 Pell 公式，$\lambda^{-j}=c(1+O(q_j^{-2}))/q_j<c/Q$。
* 在同一个上侧子列上改取 $I=s$，$\ell=q_j-10^s\asymp q_j/j$，再令 $h=\lceil\log_{10}(\ell+1)\rceil$。这时 $10^h\asymp\ell$，$h\asymp j$，误差为 $O(1/(h10^h))$。

## 单一既约有理方向的容量

一个方向指同一既约分数 $p/q$，其中 $q>0$。其所有见证为 $(u,10^I+\ell)=(vp,vq)$，$v$ 为正整数。若 $\varepsilon Q<1/16$，则**每个方向在这个尺度至多有一条不同见证**。二次范数给 $1\le4q|qx-p|$，于是 $q\ge1/(4\varepsilon)>4Q$，$v\le4\varepsilon q$。在同一 $I$ 出现两条时，两个分母都是 $q$ 的倍数且相差小于 $Q$，只能相等。若两个见证的下标依次为 $I,I+s$、$s>0$，后一倍数为 $v'q$，则
$$10^s\le \frac{v'q}{vq-Q}\le 8\varepsilon q,\qquad (v'-10^s v)q=\ell'-10^s\ell.$$
右边绝对值不超过 $10^s Q<q$，故 $\ell'=10^s\ell$，与末位要求矛盾。这解释了在题设精度下，给一个好分母分配许多不同起点的构造如何失效。[Lean 对平方根误差与公共有理方向的检验](Formal/DecimalBlocks/FixedHCoeffRotation.lean)

即使放宽到临界误差 $c/Q$，单一方向仍然至多贡献 $O(1+\log h)$ 个系数，表中第三行使这个阶数无法改小。由
$$1\le |p^2-2q^2|\le\frac{c}{vQ}\left(2\sqrt2 q+\frac c{vQ}\right)$$
可得 $vQ\le q$，因为 $vQ,q$ 都是整数且余量小于 1。若两条行均有 $v,v'\ge2$，则 $q\ge2Q$，$10^s\le v'q/(vq-Q)\le 2q/(3Q)$，上面的整除矛盾仍成立，故这样的行至多一条。其余全取 $v=1$。当 $q=Q$ 时，除 $I=0$ 外生成的系数都是 10 的倍数。当 $q>3Q/2$ 时 $(q-Q,q)$ 至多含一个十幂。当 $Q<q\le3Q/2$ 时上式迫使 $|p^2-2q^2|=1$，故 $p+q\sqrt2=\lambda^j$，$j=O(h)$（充分大 $h$ 时 $p>0$）。对非零的 $\lambda^j/(2\sqrt2\,10^h)-1$ 应用三个固定底数的对数形式下界，得到 $q-Q\gg Qh^{-C}$；从 $\lambda^j/(2\sqrt2)$ 换回 $q$ 只需 $O(1/q)$。这个区间容许 $O(1+\log h)$ 个十幂。[Matveev 界的明确陈述，定理 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf)

## 原题精度下排除有界线性起点

在本题精度，放宽后的任意 $\ell<Q$ 仍须满足 $I/n\to\infty$。二次范数先给 $10^I+\ell\ge 1/(4\varepsilon)$，所以 $I\ge n+h-O(1)$ 且 $\ell/10^I\to0$。若某个子列 $I\le Cn$，在整数向量 $(u,X,\ell)$、$X=10^I$ 上，用实处形式 $(u-\sqrt2 X-\sqrt2\ell, X,\ell)$，在 2、5 处用三个坐标形式。乘积不大于 $\varepsilon\ell\le27\cdot10^{-n}$，高度为 $\exp(O_C(n))$。非本原向量归约后乘积不增，高度不增；若本原高度有界亦已在有限条直线上。多处子空间定理给有限个真有理子空间。任一重复出现的关系 $a u+bX+c\ell=0$ 除以 $X$，由 $u/X\to\sqrt2$ 得 $a=b=0$，再由 $\ell>0$ 得 $c=0$，矛盾。这里把任意长数位的 $\ell$ 当作一个整数坐标，保留实处代价 $\ell$。[Schlickewei 的子空间定理](https://www.numdam.org/item/CM_1992__82_3_245_0/)

## 原精度可以分为两个约半长的同时窗口

取某个系数子区间 $(C-W/2,C+W/2)\subset(0,Q)$，令 $U=A+B\sqrt2$ 为 $3+2\sqrt2$ 的幂，满足
$$\sqrt{W/\varepsilon}\le U<(3+2\sqrt2)\sqrt{W/\varepsilon}.$$
设 $s=10^I+C$。若有整数 $a,b$ 满足
$$|a-\sqrt2\,s/U|,\quad |b-s/U|\ \le\ r=\sqrt{W\varepsilon}/24,\qquad
 (a,b)\equiv(-2B,A)\pmod {10},$$
则 $P=Ba+Ab$、$u=Aa+2Bb$ 给出一个真实命中，$\ell=P-10^I$ 在所选子区间，且 $I\ge1$ 时 $\ell\equiv1\pmod{10}$。确实
$$P-s=B(a-\sqrt2\,s/U)+A(b-s/U),\quad
u-\sqrt2 P=U^{-1}[(a-\sqrt2\,s/U)-\sqrt2(b-s/U)].$$
再用 $A+B\le U$ 以及 $A^2-2B^2=1$ 即得。允许不同的非零余数时可使用更多模 10 陪集，只要 $Ba+Ab\not\equiv0\pmod{10}$。

因此可先将 $[0,Q]$ 分为 $R=\lceil n^{0.011}\rceil$ 个等长区间，在其内各选一个小一点的同宽测试区间（例如宽 $W=Q/(2R)$），对全部区间使用同一 $A,B$。对双轨道
$$\big(\{10^{I-1}A\sqrt2\},\{-10^{I-1}B\sqrt2\}\big),\qquad I\ge1,$$
每个区间只需有一个 $I$ 同时落在两个半径 $r/10$ 的小弧内，中心分别为 $(-2B-\sqrt2 C/U)/10$ 与 $(A-C/U)/10$（取模一）。这由 $1/U=A-B\sqrt2$ 和 $\sqrt2/U=A\sqrt2-2B$ 直接推出。它给 $R$ 个互异的 $\ell$，无需再为单个 $I$ 枚举全部系数。新弧半径 $\asymp10^{-n/2}/\sqrt R$，约需同时匹配两段 $n/2+(\log_{10} R)/2+O(1)$ 位。代价是两个乘数约有 $(n+2h-\log_{10}R)/2$ 位，且两段必须同时匹配。现有推导不保证各个方盒真的被访问。[Lean 的坐标还原及末位检验](Formal/DecimalBlocks/FixedHCoeffRotation.lean)

## 从粗精度到词复杂度的可调尺度

设 $g\ge4$ 且在误差 $27\cdot10^{-h-g}$ 下已有 $R$ 个合格系数。取 $t=\lfloor(g-4)/2\rfloor$，$m=h+g-t$，则 $224Q10^t<10^m$。[系数单射](single-pell-coefficients.md)直接给出
$$p_{\sqrt2}(m)\ \ge\ (t+1)R.$$
例如 $R\ge h^{0.011}$ 时，达到 $Q^{-1-\delta}$ 精度的任何固定 $\delta>0$ 都已足以排除 $p(m)=O(m^{1.01})$。甚至可以让精度增益满足 $g=O(h)$、$g/h^{0.999}\to\infty$。表中的无条件结果尚未同时获得这两项增益。此处调整了取短词的位数以衡量中间命中结论的强度，原题仍要求指定的 $n+h$ 位。
