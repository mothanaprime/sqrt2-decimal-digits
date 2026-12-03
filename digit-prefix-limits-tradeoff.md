# 根号 2 的中段前缀与一般数位和的上下极限

## 一个长前缀的数位和偏低时，中间有多少短前缀偏高？

令 $S_b(N)$ 为 $\sqrt2$ 的前 $N$ 个 $b$ 进制小数位的数位和，$S_b(0)=0$，并记
$$ Q_b(n)=\frac{S_b(n)^2}{(b-1)n}\qquad (n\ge1). $$
对二进制的每个 $N\ge17$ 和十进制的每个 $N\ge3$，下列两件事至少有一件成立。

1. $Q_b(N)>9/4$。
2. 在 $\lfloor N/6\rfloor\le m\le\lfloor5N/6\rfloor$ 中有正整数 $m$ 使 $Q_b(m)>271/100$。若第一项失败，从这个 $m$ 到 $\lfloor271m/270\rfloor$ 的全部长度仍在该中段内，且每个长度 $j$ 都满足 $Q_b(j)>27/10$。这段至少有 $1+\lfloor N/1620\rfloor$ 个连续长度，因为 $\lfloor\lfloor N/6\rfloor/270\rfloor=\lfloor N/1620\rfloor$。

例如在十进制，如果 $S_{10}(N)^2\le20.25N$，中段必有 $S_{10}(m)^2>24.39m$，随后的上述连续长度均有 $S_{10}(j)^2>24.3j$。二进制的数位和就是 1 的个数。二进制在 $1,\ldots,6$ 及 $8,\ldots,16$ 两项均失败，十进制恰在 $1,2$ 失败。

**进位给出的下界。** 记 $\mu=(2(b-1)N)^{-1/2}\sum_{i=1}^N d_i\delta_{i/N}$。取有序位置对的整窗 $(0,N]$，得到
$$
 \mu^{*2}([0,1])\ge 1-\frac{(b+2)S_b(N)+2b}{2(b-1)N}.
$$
这里整数位是 1。该式是正指标平方系数的窗口下界，取整点端点无需再损失两格。当 $Q_b(N)\le9/4$ 时，对 $b=2,10$ 右侧均至少为 $1-3/\sqrt N-2/N$。[平方进位和正位置对](binary-sqrt2-fourier-liminf.md)

**只看中段就够的原因。** 令 $B=\sqrt{27/20}$，$\theta=5/6$，$t_0=\lfloor N/6\rfloor/N$。取测度 $\lambda$ 的密度为 $B/(2\sqrt x)$ 于 $(0,\theta)$，区间外为零；其总质量是 $B\sqrt\theta=\sqrt{9/8}$。把 $[0,t_0]$ 的质量搬到原点，记所得测度为 $\lambda_0$。若两项均失败，$\mu$ 的累计质量在每个 $t\ge0$ 都有上界
$$
 \mu([0,t])\le \sqrt{271/270}\ \lambda_0([0,t]).
$$
在 $t<t_0$ 用位置 $\lfloor N/6\rfloor$ 的上界和单调性，在 $t_0\le t<\theta$ 用位置 $\lfloor Nt\rfloor$ 的上界，在 $t\ge\theta$ 用整个前缀的质量。此处用于 $N\ge10^8$。取两个坐标逐个按累计质量比较，得 $\mu^{*2}([0,1])\le(271/270)\lambda_0^{*2}([0,1])$。任何被搬动的坐标原先至多为 $t_0$，另一坐标至多为 $\theta$，而 $t_0+\theta\le1$；所以 $\lambda_0^{*2}([0,1])=\lambda^{*2}([0,1])$。

**模型的精确积分。** 记 $U=27/10$、$v=1-\theta=1/6$。在 $x+y\le1$ 上对未截断的密度作二重积分得 $\pi U/8$。两端 $x>\theta$ 和 $y>\theta$ 的损失互不相交，故
$$
 J=\lambda^{*2}([0,1])=\frac{\pi U}{8}
       -\frac U2\int_\theta^1\frac{\sqrt{1-x}}{\sqrt x}\,dx .
$$
由 $x^{-1/2}\ge1+(1-x)/2$ 可将积分算到
$$
 J\le U\left(\frac{\pi}{8}-\frac{v^{3/2}}3-\frac{v^{5/2}}{10}\right)
 <\frac{63027}{63280}.
$$
最后一步只用 $\pi<355/113$ 和 $\sqrt{1/6}>20/49$。于是 $1-(271/270)J>587/1898400$，大于 $N\ge10^8$ 时的 $3/\sqrt N+2/N$。这与进位下界矛盾。若第一项失败，给出的 $m$ 满足 $(271/100)m<Q_b(N)N\le(9/4)N$，并且对 $m\le j\le\lfloor271m/270\rfloor$ 有 $S_b(j)\ge S_b(m)$。于是 $j\le\lfloor5N/6\rfloor$ 且 $Q_b(j)>27/10$。

**有限长度与全部例外。** 取 $\lfloor b^k\sqrt2\rfloor=\operatorname{isqrt}(2b^{2k})$ 恢复实际数字。位置 $k$ 的数位和 $s$ 保证所有 $k\le N\le\lfloor(4s^2-1)/(9(b-1))\rfloor$ 严格满足第一项。以下两串 $(k,s)$ 已覆盖从定理起点到 $10^8$ 的所有长度，以下更小的长度可直接逐一计算。[精确整数复算](digit_prefix_tradeoff_check.py)

| 进制 | 前缀长度和实际数位和 $(k,s)$ | 最后覆盖到 |
|---|---|---:|
| 2 | $(17,7),(22,10),(45,26),(301,153),(10404,5225),(32000,15978)$ | $113465103$ |
| 10 | $(3,9),(4,11),(6,15),(12,41),(84,407),(8181,37279),(10500,47623)$ | $111997537$ |

还可用精确积分保留渐近余量。写 $\ell=\liminf Q_b(N)$，$u=\limsup Q_b(N)$。则
$$
 \max\left\{\frac{\ell}{9/4},\,\frac{u}{27/10}\right\}\ge\frac1J=1.00433\ldots .
$$
若不等式失败，将左侧与 $1/J$ 之间的数记为 $c$。沿实现下极限的一列充分大的 $N$，端点有 $Q_b(N)\le c(9/4)$，其中段全部有 $Q_b(m)\le c(27/10)$。累积质量即由 $\sqrt c\,\lambda_0$ 控制，而进位误差趋于零，得 $1\le cJ$，矛盾。特别地，$\ell>9/4$ 或 $u>271/100$。这是两个极限之间的约束，两项也可以同时成立。

## 二进制中超过经典主项的见证可以晚到哪里？

设 $r$ 是任一正非平方整数，$A(n)$ 数 $\sqrt r$ 前 $n$ 个二进制小数位中的 1，记 $c_*=\sqrt{8/\pi}$。存在 $\delta_r,c_r>0$，使每个充分大的 $N$ 都有整数
$$
 \delta_r N^{7/9}\le n\le N,\qquad
 A(n)\ge c_*\sqrt n+c_r N^{1/6}. \tag{W}
$$
这里已保留正次项的 $N$ 尺度。合作稿用无序两项和的重复表示证明，正位置的有序对中，和值至多为 $N$ 的数量 $R(N)$ 满足 $R(N)\ge2N+c_2N^{2/3}-O_r(A(N)+1)$。其中 $c_2>0$ 只依赖 $r$。[重复表示与进位余项](critical-prefix-sum-collisions.md)

固定整数 $1\le K\le N/2$，令 $D=\max_{K\le n\le N}(A(n)-c_*\sqrt n)_+$。在 $[0,N]$ 上用累计质量 $c_*\sqrt t$ 的连续测度 $\rho$ 作比较。将 $[0,K]$ 的质量搬到原点，再另放原点质量 $D$，所得累计质量支配实际位置计数。在 $t<K$ 时这由 $A(\lfloor t\rfloor)\le A(K)$ 保证。原来 $\rho^{*2}([0,N])=\pi c_*^2N/4=2N$。原点质量 $D$ 贡献 $D^2+2c_*D\sqrt N$。其余搬移只新增原来满足 $0<x\le K,\ N-x<y\le N$ 的位置对及其交换：若两个加数都在 $[0,K]$，原和已经至多为 $N$。因此新增量恰为
$$
 2\int_0^K c_*(\sqrt N-\sqrt{N-x})\,d(c_*\sqrt x)
 =c_*^2\int_0^K \frac{\sqrt x}{\sqrt N+\sqrt{N-x}}\,dx
 \le\frac{2c_*^2 K^{3/2}}{3\sqrt N}.
$$
取 $K=\lceil\delta_r N^{7/9}\rceil$。选小的 $\delta_r$，对充分大的 $N$ 有 $K\le2\delta_r N^{7/9}$，上式不超过 $c_2 N^{2/3}/4$。若 $D>\sqrt N$，(W) 已成立；否则 $A(N)\le(c_*+1)\sqrt N$，进位的边界项最终也不超过 $c_2N^{2/3}/4$。比较 $R(N)$ 的上下界，得到 $D^2+2c_*D\sqrt N\ge c_2N^{2/3}/2$，从而 $D\gg_r N^{1/6}$，最大值在所需窗口内取得。

实际上有一整段连续的见证。在 $\lfloor N/2\rfloor$ 上应用 (W)，可得 $n\gg_r N^{7/9}$、$n\le N/2$，以及 $A(n)-c_*\sqrt n\ge c'_r N^{1/6}$。若 $0\le j-n\le (c'_r/c_*)N^{1/6}\sqrt n$，则 $c_*(\sqrt j-\sqrt n)\le c'_rN^{1/6}/2$，同时 $A(j)\ge A(n)$。这些长度均不超过 $N$，因此在每个充分大的前缀内，有 $\gg_r N^{5/9}$ 个**连续长度** $j$ 同时满足 $A(j)\ge\sqrt{8j/\pi}+(c'_r/2)N^{1/6}$。这里的连续性指前缀长度。

## 一般次数的比较

设 $d\ge2$、$a=1/d$，$S(N)$ 为固定进制下某个实代数无理数前 $N$ 位的数位和。取进位定理中的常数 $\kappa>0$：在 $S(N)=O(N^a)$ 的任一子列上，测度 $(\kappa N)^{-a}\sum_{i\le N} e_i\delta_{i/N}$ 的每个弱极限 $\mu$ 都满足 $\mu^{*d}\ge\mathbf1_{[0,1]}\,dx$。下文也适用于其他满足这一条件的非负权序列。记
$$
 B=\limsup_{N\to\infty}\frac{S(N)}{(\kappa N)^a},\qquad
 L=\liminf_{N\to\infty}\frac{S(N)}{(\kappa N)^a},\qquad
 c=\frac1{\Gamma(1+a)} .
$$
则 $B\ge c$。此外，在 $B<\infty$ 时，令 $\theta=(L/B)^d$，并令 $(X_1,\ldots,X_d,X_{d+1})$ 服从参数为 $(a,\ldots,a,1)$ 的 Dirichlet 分布。上下极限之间满足
$$
 \left(\frac{B}{c}\right)^d
 \Pr\{\max_{1\le j\le d}X_j\le\theta\}\ \ge\ 1 . \tag{1}
$$
若 $\kappa$ 取进位定理中带完整余数轨道的值，该估计仍然成立。经典加法基中的 Gamma 常数见 Stöhr 定理。Dubickas 已证明真实二进制 $\sqrt2$ 的 1 计数具有 $8/\pi$ 的平方上极限下界。这里比较同一数位序列的上下极限。[代数数的进位输入](algebraic-digit-convolution-limits.md) · [Stöhr §2，印刷页 44](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0194:00000048/full/1250,/0/default.jpg) · [Nathanson 定理 4](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=10) · [Dubickas 定理 1、3](https://doi.org/10.2298/AADM180720014D)

例如，任何实三次代数整数的二进制小数，若 $A(N)$ 数前 $N$ 位中的 1，则 $\limsup A(N)^3/N\ge3/\Gamma(4/3)^3=4.21305\ldots$，同样的结论适用于 0 的数量。此处 $\kappa=3$ 来自二进制三次进位的模 3 轨道。对 $\sqrt2$ 的十进制数位和及其九补数位和，$\kappa=18$，各自的平方除以 $N$ 的上极限至少为 $72/\pi$。这是保证存在无穷多个长度的结论。

## 截断幂函数给出累计上界

令 $N$ 沿着实现 $L$ 的子列，再取一个测度弱极限 $\mu$。总质量为 $L$，支撑在 $[0,1]$。对 $0<t<1$ 有 $\mu([0,t])\le Bt^a$。具体地，先对 $[0,t+\epsilon)$ 用开集的弱极限不等式，右端通过全前缀的上极限控制，再令 $\epsilon\downarrow0$；在 0 处也由此排除原子。若 $B=0$，极限为零，违反卷积支配，故 $B>0$。综合两个上界，可用分布函数为 $\min(Bt^a,L)$ 的测度 $\lambda$ 控制 $\mu$。$\lambda$ 的密度是 $aB x^{a-1}\mathbf1_{(0,\theta)}(x)$。

当两正测度支撑在非负半轴，累积质量次序在与正测度卷积后仍然保持。这是因为计算 $[0,1]$ 上的卷积质量时，固定其余加数后，剩下的一个加数只需落在一个以 0 为左端的区间。逐项替换给出
$$ 1\le\mu^{*d}([0,1])\le\lambda^{*d}([0,1]). $$
在单纯形 $\{x_i>0,\sum_{i=1}^d x_i\le1\}$ 上，$\prod_i x_i^{a-1}$ 的积分是 $\Gamma(a)^d/\Gamma(1+da)=\Gamma(a)^d$。再施加 $x_i\le\theta$，积分正好乘以 (1) 中的概率。由 $a\Gamma(a)B=B/c$ 即证 (1)，也得到 $B\ge c$。

## 一维积分与取等

$X_1$ 的边缘分布是 $\operatorname{Beta}(a,2-a)$。若 $\theta\ge1/2$，单纯形中至多有一个坐标严格超过 $\theta$。在 (1) 中可直接使用
$$
 \Pr\{\max X_j\le\theta\}
 =1-\frac{d}{\mathrm B(a,2-a)}
       \int_\theta^1 x^{a-1}(1-x)^{1-a}\,dx ,
$$
其中最大值只取前 $d$ 个坐标。对任意 $\theta$，单看第一个坐标且用 $x^{a-1}\ge1$，就有
$$
 1-\theta\le
 \left[(2-a)\mathrm B(a,2-a)\bigl(1-(c/B)^d\bigr)\right]^{1/(2-a)} .
$$
因此如果 $B=c(1+\delta)$，$0\le\delta\le1$，则 $B-L=O_d(\delta^{d/(2d-1)})$。例如在二次情形，$\theta\ge1/2$ 时概率是 $1-\frac4\pi(\arccos\sqrt\theta-\sqrt{\theta(1-\theta)})$，可以直接用来核对一对给定的上下极限。

若 $B=c$，(1) 迫使 $\theta=1$，因而 $L=B$，$S(N)\sim c(\kappa N)^a$。对每个 $0\le t\le1$，归一化后的 $S(\lfloor tN\rfloor)$ 都趋于 $ct^a$；用有限网格、单调性和极限的连续性，收敛对 $t$ 一致。因此在这个等号条件下，所有数位前缀的极限测度都是密度 $x^{a-1}/\Gamma(a)$。这一推导用到了同一条序列的所有短前缀。在单次缩放的覆盖问题中，已有比此幂函数质量更小的可行者。[单尺度的阶梯模型](one-sided-step-convolution.md) · [弱准范数的唯一极值](one-sided-convolution-lorentz.md)

对二进制 $\sqrt2$，还有一个逐整数的取等条件。若 $\limsup A(N)^2/N=8/\pi$，则在上述归一化 $\kappa=2$ 下，各极限均为幂函数密度。故前 $N$ 个和值的有序表示数之和为 $2N+o(N)$；极限卷积在 1 处没有原子。按真实平方进位递推求和，线性项与端点共为 $O(1+A(N))=o(N)$，于是 $\sum_{j<N}T_j=2N+o(N)$。进位均为正整数，仅有 $O(A(N)+1)$ 个对角位置可能低于 2，从而 $\sum_{j<N}|T_j-2|=o(N)$。因此除 $o(N)$ 个和值外，相邻两个进位均等于 2，且和值自身及其对角下标不写 1。对这些和值，平方递推给出恰好两个有序表示，即恰好一对不同的正位置，其数字都是 1。此结论以达到上极限下界为前提。[真实平方进位及局部公式](binary-sqrt2-fourier-liminf.md)
