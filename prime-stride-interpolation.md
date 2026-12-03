# 多个相邻素数给出几乎线性的共同分母间距

令 $N=10^k$、$H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$、$Y=H/r\asymp N^{2/5}$。固定 $C>0$、$0<\varepsilon<1$。对每个充分大的 $k$，区间 $(Y/2,Y]$ 中至少有 $\gg_{C,\varepsilon}Y/\log Y$ 个素数 $q$，使
$$
       \|s(10^q-1)\sqrt2\|>C/N
       \qquad(1\le s\le N^{1-\varepsilon},\quad s\in\mathbb Z).          \tag{1}
$$
这些 $q$ 占当尺度候选素数的正比例。单个 $q$ 同时适用于所有这些 $s$，以及后续观测的全部起点和滞后。这里的近线性下界控制 Pell 窗口中不同可行分母的间距；对实际分母的素数命中总数仍须另作估计。

## 用整数权消去自由实参数

设 $m\ge2$，$t_1,\ldots,t_m$ 为互异整数，$|t_i|\le T$、$T\ge1$。若某个 $x\in\mathbb R$、$p_i\in\mathbb Z$、$1\le s_i\le S$ 满足
$$                   |p_i-s_i(t_i x-\sqrt2)|\le E\quad(1\le i\le m), $$
则
$$
 1\le K_m E T^{2m-2}S^{(m+1)/(m-1)},\qquad
 K_m=16m^2(4m)^{2/(m-1)}.                                               \tag{2}
$$
各分母可相差很大，分数甚至无需约为最简形式。对于固定节点和 $E=C/N$，(2) 给 $\max_i s_i\gg_{m,C,t} N^{(m-1)/(m+1)}$。这说明至少一处需要大分母。某些其他分母可以很小，例如取 $x=\sqrt2/t_1$、$t_1\ne0$ 时第一处可用 $s_1=1$。

令 $U=\lceil(4m T^{m-1}S)^{1/(m-1)}\rceil$。将整数箱 $\{0,\ldots,U\}^m$ 送到整数直线，映射为 $v\mapsto\sum_i v_i s_i t_i^{m-1}$。像的基数至多 $2m UST^{m-1}+1$，严格小于 $(U+1)^m$。故有非零整数向量 $n=(n_i)$，各 $|n_i|\le U$，使最后一个矩为零：
$$  M_j=\sum_i n_i s_i t_i^j,\qquad M_{m-1}=0. $$
范德蒙德行列式 $\prod_{i<l}(t_l-t_i)$ 非零；因每个 $s_i>0$，全部 $M_0,\ldots,M_{m-1}$ 不可能同时为零。取最大的 $j$ 使 $M_j\ne0$，则 $j\le m-2$、$M_{j+1}=0$。置 $P_j=\sum_i n_i p_i t_i^j$。全部使用整数权，
$$
 |P_j+\sqrt2 M_j|
 =\left|\sum_i n_i t_i^j\big[p_i-s_i(t_i x-\sqrt2)\big]\right|
 \le m EUT^{m-2},\qquad |M_j|\le m SUT^{m-2}.
$$
对任何非零整数 $M$ 和整数 $P$，$|P+\sqrt2M|\ge1/(4|M|)$。当左侧小于 1 时，$|P-\sqrt2M|<1+2\sqrt2|M|\le4|M|$，两者的乘积绝对值为非零整数；左侧至少 1 时直接成立。因此 $1\le4m^2 E S U^2T^{2m-4}$。代入 $U\le2(4m)^{1/(m-1)}T S^{1/(m-1)}$ 即证 (2)。没有对 $x$ 的大小或算术性质作假设。

**等价的插值解释。** 令 $D_i=\prod_{l\ne i}(t_i-t_l)$ 及 $\mathcal L_i(Z)=\prod_{l\ne i}(Z-t_l)/D_i$。这些有理 Lagrange 基多项式的分母均整除 $D=\prod_{i<l}|t_i-t_l|$。另一种鸽巢映射取 $v\mapsto\sum_i (D/D_i)s_i v_i$。其权均为整数，且 $D/D_i$ 只依赖节点。与前面相同的计数给非零整数向量 $n$，满足该和为零且 $\max|n_i|=O_t(S^{1/(m-1)})$，记此上界为 $U'$。置
$$
 A(Z)=D\sum_i n_i s_i\mathcal L_i(Z),\qquad B(Z)=D\sum_i n_i p_i\mathcal L_i(Z).
$$
它们都在 $\mathbb Z[Z]$ 中，$A$ 的 $Z^{m-1}$ 系数为零，且 $A$ 在某个 $n_i\ne0$ 的节点非零。$B-(Zx-\sqrt2)A$ 在各节点取值为 $Dn_i[p_i-s_i(t_ix-\sqrt2)]$。它次数至多 $m-1$，经 Lagrange 插值其各系数都是 $O_t(U'E)$，$A$ 的各系数为 $O_t(SU')$。若 $A$ 最低非零项为 $Z^l$，对应误差系数恰为 $[Z^l]B+\sqrt2[Z^l]A$，因为 $l=0$ 时 $ZA$ 没有常数项，而 $l>0$ 时 $[Z^{l-1}]A=0$。对这个整数对使用二次下界即给固定节点时同一分母指数。上面的矩证明还保留了 (2) 中对 $T$ 的显式依赖。

## 从节点转为每个尺度上的素数

设 $q_1<\cdots<q_m$ 是跨度至多 $b$ 的素数。取 $t_i=10^{q_i-q_1}$ 和 $x=\{10^{q_1}\sqrt2\}$，则 $t_i x-\sqrt2$ 与 $(10^{q_i}-1)\sqrt2$ 相差一个整数。因此只要
$$ K_m C\,10^{(2m-2)b}S^{(m+1)/(m-1)}<N,                              \tag{3} $$
簇中必有一个 $q_i$ 满足对所有 $1\le s\le S$ 的严格排斥。这一步使用的每个数都是原来固定的 $\sqrt2$。

起始轨道也可以自由指定。对任意 $\beta\in\mathbb R$ 取 $x=\{10^{q_1}\beta\}$，同一证明把目标换成 $\|s(10^q\beta-\sqrt2)\|$，下文好素数数量的隐常数对 $\beta$ 一致。此处每个 $\beta$ 可有自己的好素数集合。完全不筛素数时还有一个直接计数：在满足 (3) 的任意长度 $b$ 的整数时间窗中至多 $m-1$ 个下标不合格，否则将这些下标直接作为簇即可。于是对 $S=N^{1-\varepsilon}$ 和下面所选 $b\asymp_\varepsilon\log N$，任意长 $V$ 的整数区间中只有 $O_\varepsilon(1+V/\log N)$ 个不合格下标。将指标进一步限制为素数时，计数需要下文的素数簇结果。

**有界跨度。** 记 $\alpha_m=(m-1)/(m+1)$。由 Maynard 定理 3.4，对固定 $m$ 有固定 $J_m$，可取 $J_m$ 个非负的 $J_m!$ 倍数作可容许移位。小素数都整除移位的公差，大素数大于移位个数，因此每个模素数下都漏掉一个剩余类。对起点区间 $[0.6Y,0.8Y]$ 应用该定理，至少有 $\gg_m Y/(\log Y)^{J_m}$ 个起点给出 $m$ 个素数，跨度至多一个固定 $b_m$；大 $Y$ 时全在候选区间内。选择 $c_{m,C}>0$ 使 (3) 在 $S=c_{m,C} N^{\alpha_m}$ 时成立。每个好素数至多来自 $J_m$ 个这些起点，故在每个充分大尺度，达到这一 $S$ 的好素数至少有 $\gg_m Y/(\log Y)^{J_m}$ 个。特别地，$m=4$ 给出指数 $3/5$。[Maynard，定理 3.4](https://arxiv.org/pdf/1405.2593#page=3)

**正比例。** 给定 $a=1-\varepsilon$，选固定 $m$ 使 $\alpha_m>a$，写 $\delta=1-a(m+1)/(m-1)>0$。选取固定 $0<\lambda\le \min\{1,5\delta/[8(m-1)\log10]\}$。若 $b\le\lambda\log Y$ 且 $S=N^a$，则 (3) 的左侧至多 $O_{m,C}(N^{1-\delta/2})$，因为 $\log Y=(2/5)\log N+O(1)$。Maynard 证明定理 3.3 时的局部计数式 (6.26) 在固定 $m,\lambda$ 下，取模 $2$ 的奇数类，给出 $\gg_{m,\lambda} Z$ 个 $Z\le n\le 2Z$，使以 $2n$ 为左端、长度至多 $\lambda\log Z$ 的区间包含至少 $m$ 个素数。取 $Z=Y/4$，在上端直接舍去 $O_\lambda(\log Y)$ 个可能的 $n$，使每个留下的区间全在 $(Y/2,Y]$ 内（左端 $2n$ 自身为偶数，不会贡献素数）。每个这样的区间至少有一个好素数，而一个好素数仅能计入 $O_\lambda(\log Y)$ 个不同的 $n$。得到 (1)，且与 $Y/\log Y$ 相比给出正比例。这里使用的是每一个二倍区间内的计数。[Maynard，证明中的式 (6.26)](https://arxiv.org/pdf/1405.2593#page=12)

**随尺度增长的簇。** 还有绝对常数 $K>0$，使对每个固定 $C>0$、每个充分大 $k$，至少
$$   Y\exp\!\big(-O((\log Y)^{1/6})\big) $$
个不同候选素数通过全部
$$             1\le s\le N\exp\!\left(-K\frac{\log N}{\log\log N}\right) . \tag{4} $$
这里与 (1) 作了不同的取舍：指数亏损随尺度趋零；给出的候选数是 $Y^{1-o(1)}$，其比例下界也随尺度减小。具体取 $Z=Y/2$、$y=\lfloor(\log Z)^{1/6}\rfloor$。Maynard 定理 3.2 在 $[Z,2Z]$ 给出 $\gg Z\exp(-\sqrt{\log Z})$ 个整数起点，令其右侧长度 $y$ 的区间至少含 $c_0\log y$ 个素数，其中 $c_0>0$ 绝对。仅用定理正文已给 $Y\exp(-O(\sqrt{\log Y}))$ 个好素数。用同文证明的式 (6.19) 可得到上述较强计数：按其证明取 $u=\lfloor y/(2\log y)\rfloor$，则 $2u\log u\le y$、$\log u\asymp\log y$，起点数 $\gg Z/((\log Z)^u\exp(O(u)))\ge Z\exp(-O(y))$。两个计数都容许舍去最多 $O(y)$ 个靠近上边界的起点。每个好素数属于至多 $y+1$ 个区间。

在每个留下的区间取 $m=\lfloor c_1\log y\rfloor\asymp\log\log N$ 个素数，$c_1$ 取充分小的绝对常数。跨度 $b\le y$。记 $A=\log N$、$S=N\exp(-K A/\log A)$，则 (3) 两侧之比的对数为
$$
 \log(K_m C)+(2m-2)b\log10+\frac{2A}{m-1}
      -K\left(1+\frac2{m-1}\right)\frac{A}{\log A}.
$$
由 (2) 的显式 $K_m$ 知首项为 $O_C(1+\log m)$，第二项为 $O(m y)=o(A/\log A)$，第三项为 $O(A/\log A)$，其常数绝对。故同一个充分大的 $K$ 对所有充分大尺度使 (3) 成立。这给出 (4)，无需把只声明固定 $m$ 的定理 3.4 用到变动的 $m$。[Maynard，定理 3.2](https://arxiv.org/pdf/1405.2593#page=3) · [证明中的式 (6.19)](https://arxiv.org/pdf/1405.2593#page=10)

反方向，Dirichlet 抽屉逼近对任意实数 $\theta$ 给 $1\le s\le\lceil N/C\rceil$ 使 $\|s\theta\|\le C/N$，所以这个分母范围的指数不能超过 $1$。

**一般无理数的适用条件。** 若 $\alpha$ 满足 $\|M\alpha\|\ge c_\alpha |M|^{-\kappa}$ 对一切非零整数 $M$ 成立，$\kappa\ge1$，只须在 (2) 的证明中换用这个下界。由
$$ c_\alpha(m SUT^{m-2})^{-\kappa}
       \le |P_j+\alpha M_j|\le m EUT^{m-2} $$
得 $1\ll_{m,\alpha,\kappa} E T^{(m-1)(\kappa+1)}S^{(\kappa m+1)/(m-1)}$。故固定节点的分母指数变为 $(m-1)/(\kappa m+1)$。当 $\alpha$ 的无理性指数为 $2$ 时可取任意 $\kappa>1$，再取充分大固定 $m$，同一素数簇论证给出 (1) 的正比例结论，把 $\sqrt2$ 换为 $\alpha$。这包含一切实代数无理数；对一般代数数，Roth 定理提供的常数非有效。对于 $\sqrt2$，(2) 所需的常数已由二次范数显式给出。[Roth，1955 年原文](https://doi.org/10.1112/S0025579300000644)

## 对原来 Pell 分母的含义

在 (1) 的好 $q$ 上，设 $f=10^q-1$。若两个候选标量提升 $p_j+B_j\sqrt2$ 满足 $B_j\in f\mathbb Z$ 且 $|p_j-\sqrt2B_j|\le C/(2N)$，其分母不同时有 $|B_1-B_2|> fN^{1-\varepsilon}$。否则作差即违反 (1)。因此同一 $q$ 的所有时间和所有 $d=qt$ 共享这一间距。如目标 $Q$ 也通过相同的近整数误差初筛，则相同推理使其与一切 $B_j\ne Q$ 的候选分离。初筛和内点范数环带的区分，以及共同导子如何转为实相位窗口，见原来的三点版本。[三点界及窗口恢复](prime-stride-clusters.md) · [真实素数行的相位判据](unit-window-prime-phase.md)

同一选步还能保留一个关于真实素数行数的旧界。固定 $0<\eta<1/2$，只计范数素数 $\ell$ 满足 $\operatorname{ord}_\ell(10)\le N^{5/4-\eta}$ 的内点（$\ell=2,5$ 的边界可另计）。在达到 (4) 的好步长中，至少有一个 $q$ 使这些行的组平均为 $O_\eta(N^{1-\eta+o(1)})$。确实，取时间截止 $J=\lceil N^{1-\eta}\rceil$，每个滞后的早段孤立命中至多 $1+J/k$。晚段有 $\log\ell\gg J$，范数全表互异；令 $T=N^{5/4-\eta}$，则所计的各素数都整除 $\prod_{a\le T}(10^a-1)$，对数预算 $O(T^2)$。对 (4) 的好 $q$ 平均并除以 $r-1$，晚段至多 $O(T^2/(J N^{1/2-o(1)}))$。这留下大乘法阶的真实素数行，与低阶部分的计数有不同的算术困难。[全表唯一性及小阶估计](private-prime-graphs.md) · [有限多移位的 Lean 证明](Formal/DecimalBlocks/PrimeStrideMoments.lean)
