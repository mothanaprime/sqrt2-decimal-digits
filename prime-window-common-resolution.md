# 公共导子需要多深才能分开同组因子的子集乘积

令 $X=10^q$、$G=X-1$，令 $J$ 为 $r/4\le j<r/2$ 中的奇整数，$r=\lfloor N^{1/10}\rfloor$。对 $j\in J$ 置
$$
 W_j(T)=(1+T^j)/(1+T),\qquad P_S(T)=\prod_{j\in S}W_j(T)\quad(S\subseteq J).
$$
$W_j(X)$ 是实际候选滞后 $2qj$ 的分母因子。浅导子的一侧已有构造：在 $h\le c\sqrt{r/\log r}$ 时，有 $\exp(c'r)$ 个子集乘积，在模 $X^{\lfloor r/4\rfloor}G^h$ 下相同，而且在每个足够晚的实际私有素数模下两两不同。[共同因子与计数](prime-window-common-kernel.md)

**深导子的分离。** 若 $S\ne S'$、$|S|=|S'|$ 且
$$
                 P_S(X)\equiv P_{S'}(X)\pmod{G^h},
$$
则对充分大的 $k$，有 $h\le \lfloor(16/7)\sqrt r\rfloor+4$。若同时要求模 $X^2$ 相同，等基数这一假设自动成立。因此在超过这个深度后，公共模数 $X^2G^h$ 区分**全部**这些子集乘积。这里比较的是明确的分母因子乘积，原来的 $P_q(N)$ 仍然计不同素数的实际命中。

**从数值同余恢复泰勒系数。** 设 $F(T)=P_S(T)-P_{S'}(T)$。若 $j_*$ 是对称差中的最大指标，消去两乘积共有的非零多项式后，一个本原 $2j_*$ 次单位根使含 $W_{j_*}$ 的一侧为零，另一侧不为零，所以 $F\ne0$。$F(1+z)$ 的各整数系数绝对值小于 $G$。事实上 $W_j(T)$ 的系数为交替的 $\pm1$，故 $W_j(1+z)$ 的系数绝对值之和至多 $\sum_{d<j}2^d<2^j$。所以 $F(1+z)$ 的系数绝对值之和至多 $2^{1+\sum_{j\in J}j}\le 2^{1+r^2}$，而 $q\asymp N^{2/5}\gg r^2$。代入 $z=G$ 后已知 $G^h\mid F(1+G)$，从最低次开始取模 $G$，再除以 $G$，前 $h$ 个系数必须依次为零。因此 $F$ 在 $1$ 处的零点重数至少为 $h$。

若已知两乘积模 $X^2$ 相同，则 $W_j(X)\equiv 1-X\bmod X^2$，因为 $j\ge3$。于是 $P_S(X)\equiv1-|S|X\bmod X^2$。两个集合的基数差的绝对值至多为 $r<X$，所以基数相等。

**从因子乘积回到次数不到 $r$ 的有界系数多项式。** 写 $d_j=\mathbf1_S(j)-\mathbf1_{S'}(j)$，有 $\sum_j d_j=0$。以 $T=e^t$ 代入，用 $W_j(1)=1$，在 $t=0$ 附近取实对数可知
$$
 \sum_j d_j\log W_j(e^t)=O(t^h),\qquad
 \log W_j(e^t)=\tfrac{j-1}{2}t+\log\cosh(jt/2)-\log\cosh(t/2).
$$
$\log\cosh t$ 的每个正偶次系数均非零。一个直接证明是把 $\tan t$ 代入 $f'=1+f^2$，由常数项递推可知其每一奇次系数严格为正，再用 $\tanh t=-i\tan(it)$ 并对 $\tanh t$ 积分。比较系数得 $\sum_j d_j j^{2v}=0$ 对每个 $0<2v<h$ 成立。$v=0$ 由等基数补齐。

取 $m=\max\{j:d_j\ne0\}$，构造
$$
                 A(T)=\sum_{d_j\ne0}d_j(T^{m+j}+T^{m-j}) .
$$
这是次数 $2m<r$ 的整系数多项式，常数项为 $\pm1$，其余系数的绝对值至多 1。又 $A(e^t)=2e^{mt}\sum_j d_j\cosh(jt)$。偶矩相等给 $A(e^t)=O(t^h)$，故原多项式在 $1$ 处也至少 $h$ 重。应用 Borwein、Erdélyi、Kós 定理 2.4，其零点重数至多为 $\lfloor(16/7)\sqrt{2m}\rfloor+4$，即得结论。[作者原文，定理 2.4](https://people.tamu.edu/~terdelyi/papers-online/PLMS.pdf)

上下界就 $r$ 的幂而言都落在 $r^{1/2+o(1)}$，仍有对数间距。深度增大时这里区分的是所构造的全部子集乘积。要在原研究问题中使用这一分离，还须证明实际素数所选的生成元携带这些因子的可识别信息。[核与导子的 Lean 有限步骤](Formal/DecimalBlocks/PrimeWindowCommonResolution.lean)

**一个可直接复算的同余。** 取 $S=\{11,17,21,23\}$、$S'=\{13,15,19,25\}$。尺度满足 $r>50$ 时，这八个数都可作为 $2j<r$ 的实际标签，单独这个例子无需限制 $j\ge r/4$。有精确恒等式
$$
 (1+T)^4\big(P_S(T)-P_{S'}(T)\big)
       =T^{11}(1-T^2)(1-T^4)(1-T^8)(1-T^{36}).
$$
故这两个乘积模 $X^{11}G^4$ 相同。当 $G>144$ 时，模 $G^5$ 已经不同，因为差在 $T=1$ 处的四次项系数恰为 $2\cdot4\cdot8\cdot36/16=144$。这个例子用到的两个标签集的三次幂和并不相同，仍可达到四重零点，原因正是 $\log\cosh t$ 缺少三次项。代入 $x=T^{11}$、$y=T^2$ 的恒等式已由 Lean 在任意交换环中验证。[有限恒等式](Formal/DecimalBlocks/PrimeWindowCommonResolution.lean)

## 更多分母因子也有分离深度

固定 $0<\theta<1$，记 $D=\lfloor\theta r\rfloor$。在 $D\le n<r$ 内舍去 $3$ 的幂，令 $e_n=3^{v_3(n)}<n$、$V_n(T)=(T^n-1)/(T^{e_n}-1)$。容许指数 $0\le a_n\le A$。若 $A r^2=o(q)$，则不同指数向量的两个乘积模 $X^D G^h$ 相同必然要求
$$
                       h=O_\theta\!\bigl(\sqrt{r(1+\log(A+1))}\bigr).
$$
特别在二元指数 $A=1$ 下，仍有 $O_\theta(\sqrt r)$ 的分离深度。对这一因子族，[浅层的大量同余](prime-window-common-kernel.md)还允许 $A$ 随尺度增长。

令 $b_n$ 为两个指数向量的差，$H_e=\sum_{n:e_n=e}b_n$。两个乘积差的原系数、以及在 $1+z$ 处展开的系数，绝对值均至多 $2\exp(C A r^2)$，因为 $V_n$ 是系数为零一的次数小于 $n$ 的多项式。这个量小于 $G<X$。分别在两个底数上逐位除，便知两个乘积在 $T=0$ 的前 $D$ 项、在 $T=1$ 的前 $h$ 项都相同。在 $T=0$ 看两乘积之比，分子因子 $1-T^n$ 在前 $D$ 项都是 1，故 $\prod_e(1-T^e)^{-H_e}=1+O(T^D)$。若最小的非零 $H_e$ 满足 $e<D$，比较 $T^e$ 的系数就得矛盾。因此 $H_e=0$ 对 $e<D$ 成立，对 $e\ge D$ 则 $|H_e|\le A r/e=O_\theta(A)$。

在 $T=e^t$ 看两乘积之比的对数，常数项因 $h\ge1$ 相消。写 $L(t)=\log(\sinh(t)/t)$，每个 $V_n(e^t)$ 的对数为
$$
 \log(n/e_n)+(n-e_n)t/2+L(nt/2)-L(e_nt/2).
$$
由 $L(2t)-L(t)=\log\cosh t$，它的每一正偶次系数也非零。设 $s_j$ 为 $j=n$ 处的 $b_n$ 以及 $j=e$ 处的 $-H_e$，其余位置填零。这两类下标互不相交，故 $s_j$ 不全为零，且总和为零、所有低于 $h$ 的正偶矩都为零。如上构造对称多项式，其次数小于 $2r$、系数绝对值至多 $C_\theta A$、常数项为非零整数。归一化使系数绝对值至多 1 后，常数项的绝对值至少 $1/(C_\theta A)$。应用同一论文定理 2.8（其参数取不小于 $\sqrt{\log(C_\theta A)}$ 的整数）即得上界。若该参数的平方已经大于等于多项式次数，直接用次数上界也足够。[Borwein–Erdélyi–Kós，定理 2.8](https://people.tamu.edu/~terdelyi/papers-online/PLMS.pdf)
