# 十进制平方根的临界数位和与数字 1、2

令 $S(n)$ 为 $\sqrt m$ 前 $n$ 个十进制小数位的数位和，$D_j(n)$ 为其中数字 $j$ 的次数，$m$ 是固定正非平方整数。存在仅依赖 $m$ 的常数 $c,C>0$，使每个充分大的 $N$ 及任意 $0\le\lambda\le1$ 均满足
$$
 \max_{1\le n\le N}\left(S(n)+\lambda[D_1(n)+2D_2(n)]-\sqrt{72n/\pi}\right)
 \ge c\min(N^{1/6},\lambda\sqrt N)-C. \tag{1}
$$
特别是每个前缀可以取 $\lambda=N^{-1/3}$，仍有 $N^{1/6}$ 阶的正次项。对原来的 $S$，若所有充分大的 $x$ 都有 $\#\{i\le x:e_i\ge3\}\gg\sqrt x$，同一证明给出无加权的 $N^{1/6}$ 次项。另一条充分条件只用一个尺度：若 $\#\{i\le N/2:e_i\ge4\}\ge aN^{1/3}$，其中 $a>0$ 固定，则在此前缀中同样有无加权的 $\gg_{a,m} N^{1/6}$ 次项。是否能在实际 $\sqrt2$ 上无条件去掉式 (1) 的附加项仍待证。

## 一个和值何时迫使平方进位超过 2？

以下证明同时处理所有固定偶进制 $b$。令 $g=b-1$，$p=\lfloor\sqrt m\rfloor$，$e_s$ 为第 $s$ 个小数位，$r_s=\sum_{i+j=s,\,i,j>0}e_i e_j$，$q_s=r_s+2pe_s$。平方恒等式给正整数尾 $T_j=\sum_{h\ge1}q_{j+h}b^{-h}$ 和 $bT_{s-1}=q_s+T_s$，其中 $T_0=m-p^2$。令 $\delta_0=1$；$s\ge1$ 时，若 $s=2i$ 且 $e_i$ 为奇数则置 $\delta_s=1$，否则为 0。将递推模 2 得 $T_s\ge2-\delta_s$。边界 $T_N\ll_{b,m}S(N)+1$ 来自 $r_{N+h}\le g[S(N)+gh]$ 及几何级数。[整数尾及其边界](binary-sqrt2-fourier-liminf.md)

取 $a=\lceil\sqrt g\rceil$、$a_+=\lfloor\sqrt g\rfloor+1$，记 $G(n)=\#\{i\le n:e_i\ge a\}$、$H(n)=\#\{i\le n:e_i\ge a_+\}$。对和值 $s$，$v_s$ 表示两端数字均至少为 $a$ 的严格无序对 $i<j$ 的个数；$u_s$ 将两端最低数字提高至 $a_+$。因
$$q_s\ge2g v_s+2(a_+^2-g)u_s,$$
当 $v_s\ge1$ 时，代入 $b(T_{s-1}-2)=q_s-2g+(T_s-2)$ 即可；当 $v_s=0$ 时，直接用 $T_{s-1}\ge2-\delta_{s-1}$。两种情形统一得到
$$
 b(T_{s-1}-2)\ge2g(v_s-1)_++2(a_+^2-g)u_s-\delta_s-b\delta_{s-1}. \tag{2}
$$
十进制 $a=3,a_+=4$：一对 3 的有序贡献刚好达到 18，要靠重复表示才有余量；同一和值上的一对至少为 4 的数字已经有余量。

令 $n_0=\lfloor N/2\rfloor$，$G_0=\{i\le n_0:e_i\ge a\}$。记 $L(G_0)$ 为其所有和值的无序表示超过一次的总量，允许对角。把两端都限于 $[1,n_0]$ 后，删去对角至多损失 $|G_0|$，故 $\sum_{s\le N}(v_s-1)_+\ge L(G_0)-|G_0|$；又有 $\sum_{s\le N}u_s\ge\binom{H(n_0)}2$。对 (2) 求和，由 $\sum q_s=g\sum_{s=1}^N T_{s-1}+T_0-T_N$、$\sum_{s=0}^N\delta_s\le1+S(N)$，得到
$$
 R(N)=\sum_{s\le N}r_s\ge 2gN+
 \frac{2g^2}{b}L(G_0)+\frac{2g}{b}(a_+^2-g)\binom{H(n_0)}2-O_{b,m}(S(N)+1). \tag{3}
$$
在 $R(N)\le S(N)^2$ 中只保留主项，可见每个充分大的 $t$ 都有 $S(t)\ge c_0\sqrt t$，其中 $c_0>0$ 固定。

## 小数位的权只在需要时加入

记 $U(n)=\sum_{i\le n,\,e_i<a}e_i$，$W_\lambda=S+\lambda U$，$R_\lambda(N)$ 为把 $r_s$ 的两个因子分别替换为相应权值后的有序对总和。展开乘积，并仅保留 $i,j\le n_0$ 的交叉项，有
$$ R_\lambda(N)-R(N)\ge 2\lambda U(n_0)S(n_0). \tag{4} $$

取 $c_1=c_0/(2g)$。按重复表示定理取只依赖 $c_1$ 的固定整数 $J$，置 $h=\lfloor n_0/J\rfloor$。若每个 $t=jh$（$1\le j\le J$）都有 $G(t)\ge c_1\sqrt t$，该定理的有限网格证明给 $L(G_0)\gg_{b,m}N^{2/3}$。若某个网格点不满足，则 $U(n_0)\ge S(t)-gG(t)\ge c_0\sqrt t/2\gg_{b,m}\sqrt N$，由 (4) 获得 $\gg_{b,m}\lambda N$ 的余量。这两项只依赖当前前缀。若 $g$ 不是完全平方数，则 $G=H$，对 $n_0$ 单独分这两种情形就够：若 $G(n_0)\ge c_1\sqrt{n_0}$，式 (3) 的二项式直接给 $\gg N$。因此
$$
 R_\lambda(N)\ge2gN+c_{b,m}\begin{cases}
 \min(N^{2/3},\lambda N), & g\text{ 是完全平方数},\\
 \lambda N, & g\text{ 不是完全平方数}
 \end{cases}
 -O_{b,m}(S(N)+1). \tag{5}
$$
有限网格只用 $0$ 到 $n_0$ 的位置。条件版若已知 $G(t)\ge c'\sqrt t$，可直接以 $c'$ 选 $J$，并在 (3) 保留 $L(G_0)$。[重复表示的三步路及网格证明](critical-prefix-sum-collisions.md)

写 $c_b=\sqrt{8g/\pi}$，$D=\max_{0\le n\le N}(W_\lambda(n)-c_b\sqrt n)_+$。对累计上界 $c_b\sqrt t+D$ 两次作单调积分比较，得到
$$ R_\lambda(N)\le2gN+2c_bD\sqrt N+D^2. $$
若 $D\ge\sqrt N$，所需下界直接成立；否则 $S(N)+1\ll_b\sqrt N$。结合 (5) 即得 (1) 中带正部的最大值。去掉正部只需调整常数：当右侧主项有界时，总可取固定 $n=1$。$g$ 不为平方时，同样得到 $D\ge c_{b,m}\lambda\sqrt N-O_{b,m}(1)$。因此对固定 $\lambda>0$，$W_\lambda(n)/\sqrt n$ 的上极限严格超过 $c_b$，适用于原起点的四进制和八进制加权数字。阈值分别为 $a=2,3$。[累计函数的卷积比较](critical-digit-profile-stability.md)

**原数位和若达不到这一次项。** 在十进制，假设一列 $N\to\infty$ 满足 $\max_{n\le N}(S(n)-c_{10}\sqrt n)_+=o(N^{1/6})$。此时 $R(N)-18N\le o(N^{2/3})$。式 (3) 给该列上的 $H(\lfloor N/2\rfloor)=o(N^{1/3})$。另外，对任意固定 $c'>0$，取适用于 $G(t)\ge c'\sqrt t$ 的网格。若某个这样的前缀上所有网格点都达标，会有 $R(N)-18N\gg_{c',m}N^{2/3}$，故最终每个前缀都含有一个 $t\asymp_{c',m}N$ 满足 $G(t)<c'\sqrt t$。由 $S(t)\ge c_0\sqrt t$，再对 $c'\downarrow0$ 取对角子列，得到 $t\to\infty$ 且
$$
 \frac{D_1(t)+2D_2(t)}{S(t)}\longrightarrow1.
$$
这里的 $t$ 可以小于相应的 $N$；前一条对于数字 4 至 9 的界用的是明确的 $\lfloor N/2\rfloor$。

## 数位和与奇数字个数的无加权二择一

同一固定偶进制、同一真实起点上，令 $O(n)=\#\{i\le n:e_i\text{ 为奇数}\}$，$c_2=\sqrt{8/\pi}$。存在 $c_{b,m}>0$，每个充分大的 $N$ 都有
$$
 \max_{1\le n\le N}\max\{S(n)-c_b\sqrt n,\ O(n)-c_2\sqrt n\}
 \ \ge\ c_{b,m}N^{1/6}. \tag{6}
$$
十进制中第二项直接计数 $1,3,5,7,9$ 出现的总次数。哪一项达到门槛可以随 $N$ 改变。

设 $D_S=\max_{n\le N}(S(n)-c_b\sqrt n)_+$。只须考虑 $D_S\le\sqrt N$。此时 $S(N)\ll_b\sqrt N$，两次累计比较给 $R(N)\le2gN+O_b(D_S\sqrt N)$。利用 $g\sum_{s=1}^N(T_{s-1}-2)=R(N)-2gN+2pS(N)-T_0+T_N$ 与 $T_j\ge2-\delta_j$，可知 $0\le j<N$ 中 $T_j\ne2$ 的位置数至多 $C_{b,m}(1+D_S)\sqrt N$。去掉其两侧相邻的行，再去掉末端及有线性项或非零对角项的行，总共排除至多同阶的行。每个剩余的 $s$ 满足
$$
 T_{s-1}=T_s=2,\qquad \sum_{i<j,\ i+j=s}e_i e_j=g .
$$
因 $g$ 为奇数，必有一个奇数位与另一个奇数位配对。故前 $N$ 个和值中，奇数位位置完全没有无序表示的个数 $Z$ 满足 $Z\le C_{b,m}(1+D_S)\sqrt N$。

若 $D_S\ge a N^{1/6}$，其中 $a>0$ 为稍后选定的常数，(6) 已成立。否则 $Z\le C_{b,m}(1+aN^{1/6})\sqrt N$。令 $O_0$ 是前 $\lfloor N/2\rfloor$ 位中的奇数字位置集，取三步路证明中适合 $c'=1/2$ 的固定网格。在每个网格端点 $t\asymp N$，$[1,t]$ 至少有 $t-Z\ge t/2$ 个和值被表示；这些表示的两个端点均不超过 $t$。于是 $O(t)\ge\sqrt t/2$，足以给 $L(O_0)\ge c_3N^{2/3}$，$c_3$ 可取绝对常数。由 $O_0$ 的每一对都贡献一个不大于 $N$ 的和值，实际奇数位位置的有序对总数满足
$$
 R_O(N)\ge 2(N-Z)+2L(O_0)-O(\lfloor N/2\rfloor).
$$
此处最后的 $O(\lfloor N/2\rfloor)$ 是前 $\lfloor N/2\rfloor$ 位的奇数字个数，用于扣掉对角的重复计数；它至多 $S(N)\ll_b\sqrt N$。取 $a<c_3/(2C_{b,m})$，对充分大 $N$ 就有 $R_O(N)\ge 2N+c_3N^{2/3}$。再次应用累计函数比较，这次给奇数字集合以单位权、以 $c_2\sqrt n$ 为基准，即得第二项的 $N^{1/6}$ 余量。

## 二进制分组给出的无加权结论

另取 $b=2^k$、$k\ge2$，$S_j(n)$ 表示跳过 $j$ 个二进位后，每 $k$ 位分成一组的真实 $b$ 进数位和，$0\le j< k$。令 $A_2$ 数二进位 1。远离两端的每一比特在 $k$ 种对齐方式中恰获得总权 $b-1$，因而
$$ \sum_{j=0}^{k-1} S_j(n)=(b-1)A_2(kn)+O_b(1). $$
真实二进制已有无穷多个 $t$ 满足 $A_2(t)\ge\sqrt{8t/\pi}+c_m t^{1/6}$。取 $n=\lceil t/k\rceil$；累计数单调，平方根主项仅相差 $O_b(1)$。平均并选无穷子列上的同一 $j$，得到
$$ S_j(n)\ge (b-1)\sqrt{\frac{8n}{\pi k}}+c_{b,m}' n^{1/6}\quad\text{无穷次}. $$
这个主系数与 $c_b$ 的比为 $\sqrt{(b-1)/k}>1$。原数是同一个 $\sqrt m$ 的 $k$ 个固定比特起点之一；等价地，这是 $\sqrt{4^jm}$ 的原起点结果。所得 $j$ 未能预先指定为 0。[真实二进制的无条件次项](critical-prefix-sum-collisions.md)

把二进制对高和值的论证直接替换为“非零位置数至少为平方根阶，所以超过任给定常数重数的和值必很多”会触及已知难题。即使所有非零数字均为 1，单纯由 $A(x)\gg\sqrt x$ 排除所有和值具有至多 $g\ge2$ 个无序表示，便会解决关于无限 $B_2[g]$ 集的密度问题。平方进位提供了额外约束 (2)；难点集中在单积严格低于 $g$ 的那些小数字。[Cilleruelo 的论文与问题表述](https://matematicas.uam.es/~franciscojavier.cilleruelo/Preprints/probabilistic%20constructions%20of%20B2g.pdf)

对 $b=2,4,6,8,10,16,26$ 及 $m=2,3,5,7,11$，用整数平方根的上下两个平方不等式认证每组前 256 位。共 8,960 行真实进位逐一通过 (2)，其中 8,596 行含同和值的重复高位对，7,503 行含一对单积严格超阈的高位。满足 (6) 证明中全部筛选条件的 6 行都包含一对奇数字。程序还在每个前缀以精确整数检验 $\lambda=1/5$ 的 (4)。[独立复算程序](even_base_small_digit_premium.py)

Lean 已验证式 (2) 从整数进位递推、例外位下界和单行数字积预算推出，式 (4) 对任意包含所选笛卡尔积的有限位置对集成立，以及式 (6) 中任意有限行的乘积和为奇数必有一对奇数因子。有限网格分支、无穷子列和数位和的渐近比较采用上面的书面证明。[Lean 模块](Formal/DecimalBlocks/EvenBaseSmallDigitPremium.lean)
