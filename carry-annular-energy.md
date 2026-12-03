# 删去早期固定比例后，晚窗均方根仍控制 7 的次数

用[有限前缀稿](carry-mirror-prefix.md)式 (3)–(5) 的十进重置列，$c=1/5$。记
$$
 B(a,N)=\max_{F=L,L'}\left(\frac{\sum_{a\le j<N}|F_j|^2}{N-a}\right)^{1/2}.
$$
对每个固定 $0<\delta<1$，存在 $0<\alpha<1-\delta$ 与 $b>0$，使所有充分大 $N$ 满足
$$
 1+B(\lfloor\alpha N\rfloor,N)\ge
 b\min\{K(\lfloor(1-\delta)N\rfloor),\sqrt N\}.                    \tag{1}
$$
同一对常数可用于任意 $1<X<2$ 的无理输入，只须把平方进位的常数 $800$ 换成 $400X^2$ 再作差。单列平方进位的整数性只在原数时使用。这里没有证明可任意指定左端比例。

**对真实平方根的推论。** 取 $\delta=1/2$ 并固定相应的 $\alpha$。若 7 无限，晚窗统计量趋于无穷。若 7 有限，两个最终半区计数为 $U,V$，[历史均值证明](carry-reset-history.md)在任意充分晚、长度趋于无穷的窗上仍成立。因此两种情况都给
$$
 \liminf_{N\to\infty}B(\lfloor\alpha N\rfloor,N)
 \ge720\max(U_n,V_n)\qquad(\text{每个已知前缀 }n).
$$
[百万位复算](carry-mirror-prefix.md)给右端 36059040。因此任取严格低于它的正门槛，每个充分晚的这种窗里都有一个绝对值过门槛的读数。几何分窗即知对每个固定 $0<\theta<1$，在 $[N^\theta,N]$ 至少有 $\gg_\theta\log N$ 个不同位置。两列中取较大绝对值，允许位置之间换列。这个结论不能从全前缀均方根下界直接推出。

## 删掉旧段的费用

反设 (1) 不成立。沿反例序列令 $N\to\infty$、$a/N\to0$，且
$$
 M=1+B(a,N)=o(\sqrt N),\qquad M=o(K(\lfloor(1-\delta)N\rfloor)).
$$
可以令 $a\to\infty$。下文常数一致。沿用 $C=(1-z)^{-1}$、$P=1-10z$、$H=L/200-4XW$，
$$
 S(S-cC)=4YW-W^2+R,\quad PR=H,\quad L'-L=800PCW .
$$
由 $PCW=10W-9CW$ 得晚段 $CW,H$ 的系数二范数为 $O(\sqrt N M)$。$R$ 从右端往回用比值 $1/10$ 求和，同样成立，另有末项在第 $j$ 处的贡献 $O(N10^{j+1-N})$。旧段逐项 $R_j,(CW)_j=O(K(j+1))$，由第一个恒等式直接展开。

取固定大 $D$、$r=e^{-D/N}$。圆上各积分以 $(1-r^2)dt/(2\pi)$ 归一，方括号用于按 $(1-r^2)r^{2j}$ 加权的系数平均。令 $V_h$ 为保留至 $h$、到 $2h$ 线性降至零的乘子，$m=\lfloor N/2\rfloor$。关键是
$$
 \|R\|_1\ll e^{-D/5}+o_D(1),\qquad
 \|1_{|t|\le N^{-1/2}}W\|_2\ll e^{-D/5}+o_D(1).
$$
这里先固定 $D$ 再让 $N$ 增长。

* 对 $R-V_mR$，在半径 $\sqrt r$ 上由乘积式和 Cauchy 得归一一范数 $O(1)$。$V_m$ 是两倍 Fejér 平均减一次较短平均，算子范数至多 3。余项消失到 $m$ 阶，除去 $z^m$ 后用 Poisson 收缩，从而在 $r$ 上只花 $O(e^{-D/5})$。
* 对旧段 $V_aR$ 在半径 $\rho=e^{-1/a}$ 用同一乘积估计，普通圆一范数 $O(a)$。从 $\rho$ 放到 $r$ 的代价至多 $(r/\rho)^{2a}=O(1)$，由反转次数至多 $2a$ 的多项式再作 Poisson 收缩得到。因此旧段归一费用 $O(Da/N)$。若直接取旧系数的平方和，这一步会损失一个幂。
* $(V_m-V_a)R$ 只用晚段，末项几何尾被 $V_m$ 的线性下降压成二范数 $O(1)$。Cauchy 给归一圆一范数 $O_D(M/\sqrt N+1/N)$。
* 以 $(1-z)V_m(CW)$ 近似 $W$，误差同样用消失阶和径向收缩。近似式系数一致有界，因为相邻权差 $O(1/m)$ 乘 $O(m)$。其中 $(1-z)V_a(CW)$ 也有一致有界系数，归一二范数 $O(\sqrt{Da/N})$。余下部分在小弧上用 $|1-z|\ll_D N^{-1/2}$ 和晚段二范数即得所需。

另有 $[W]=o_D(1)+O((1+D)e^{-2D})$，直接对 $CW$ 作分部求和。其中第二项来自 $N$ 以后的平凡界。

## 从极短的一段推出整个前缀稀疏

令 $\ell_j$ 为命中时距相应外端点的距离，未命中取零。照[有限前缀稿式 (6)](carry-mirror-prefix.md)，
$$
 [\ell]\ll e^{-D/5}+o_D(1).
$$
具体地，令 $A=S-cC$，$|SA|-\Re(S\overline A)$ 非负且不超过 $c^2|C|^2/2$，所以在小弧外积分为 $o_D(1)$。弧内用 $2|SA|$ 和上面两项估计。再积分 $|SA|\ge4\Re(Y\overline W)-|W|^2-|R|$，用 Parseval 和逐项式 $4Y_jW_j-W_j^2=(1-c)S_j+2W_j+4\ell_j$ 即得。

距外端点小于 $10^{-202}$ 的命中随后至少 200 位不可能再命中。因此
$$
 [S]\le(1-r^2)/(1-r^{402})+10^{202}[\ell].
$$
一次选足够大的固定 $D$，使右边最终小于 $1/150$。取 $t=\lfloor N/(2D)\rfloor$，其前 $t$ 项每项权至少 $(1-o(1))/(et)$，故 $K(t)<t/40$。

记 $A_n=\sum_{j=1}^n K(j)$，$P_n=\sum_{i+j<n}S_iS_j$。累加乘积式得到对全部 $a<n\le N$ 一致的
$$
 |P_n-cA_n|\ll aK(a)+NM=o(N^2).                                 \tag{2}
$$
两个含 $W$ 的积在求和后分别用 $CW$ 与有界系数的卷积控制，$R$ 用前述倒推，末项总共只花 $O(N)$。

每个有序对至少一个坐标小于 $\lceil n/2\rceil$，因而
$$
 P_n\le2K(\lceil n/2\rceil)K(n),\qquad
 A_n\ge(n/2)K(\lceil n/2\rceil).
$$
在 $n=t$ 代入，系数 $2/40<c/2$，故 $K(\lceil t/2\rceil)=o(N)$。若某个固定比例 $u$ 已有 $K(\lfloor uN\rfloor)=o(N)$，令 $n=\min(N,2\lfloor uN\rfloor)$。则 $P_n=o(N^2)$，从而 $A_n=o(N^2)$。又 $2A_n\ge K(n)^2$，因为计数每次最多增一。有限次翻倍即得 $K(N)=o(N)$。

最后 $P_N=o(A_N)$，而 $aK(a)\le aA_N/(N-a)=o(A_N)$。回到 (2) 的精细费用即得 $A_N\ll NM$，违反反例假设。整个推导不需要卷积支撑定理。

[Lean 的有限部分](Formal/DecimalBlocks/CarryAnnular.lean)核对有序对覆盖、两次标量吸收和下文的逐项截断。圆积分与极限仍是书面证明。

## 逼近一阶端点，可以慢过任意预定的对数

其实存在只依 $\delta$ 的固定 $\alpha,b>0$，使每个充分晚的窗至少满足下列一个条件。令 $D_j=\max(|L_j|,|L'_j|)$，横线表示 $[\lfloor\alpha N\rfloor,N)$ 的平均。
$$
 \boxed{\quad\overline{D^2}\ge bN
 \qquad\text{或}\qquad
 1+\overline D\ge bK(\lfloor(1-\delta)N\rfloor).\quad}            \tag{3}
$$
证明只改上一段反设。现在两条件同时失败且 $b,\alpha\to0$，故仍有 $M=o(\sqrt N)$，足够完成能量估计。在 (2) 把 $NM$ 改成 $N(1+\overline D)$，因为三个序列 $CW,H,R$ 的晚段绝对和本来只用一阶平均，几何尾仍只花 $O(N)$。此费用由 Cauchy 仍是 $o(N^2)$。其余逐字成立，末步迫 $K(\lfloor(1-\delta)N\rfloor)\ll_\delta 1+\overline D$，矛盾。

于是对任意固定非负有限函数 $\Phi$，只要求 $\Phi(t)/t\to\infty$，都有
$$
 7\text{ 无限出现}\quad\Longleftrightarrow\quad
                   \overline{\Phi(D)}\longrightarrow\infty .
$$
同一 $\alpha$ 对全部这些函数通用。若无限却有一列窗的该平均有界，则 $\overline D$ 有界，第二支不成立。又逐项 $D_j\le C N$。任给 $A>0$，取 $T$ 使 $t>T$ 时 $\Phi(t)\ge At$，则
$\overline{D^2}/N\le T^2/N+(C/A)\overline{\Phi(D)}$。先沿子列取上极限再令 $A$ 增长，第一支也不成立。有限时 $D_j$ 只取有限多个整数值，直接得到反向。

若恰取一阶且仅在某列晚窗上 $\overline D\le H$，无限支仍迫这些窗各有一项 $D_j\ge bN/H$。若一阶平均在全程有界，另见[尖峰附近的反号和方差](carry-peak-partners.md)。这一步没有排除一阶例外。

结合[进位格距](carry-reset-late-peaks.md)，对真实平方根还可把本文开头的**单点绝对峰**门槛升到 36059840，允许等号。同一个足够小的固定 $\alpha$ 即可。这一提升只对峰值主张，均方根仍用原下界。
