# 十进制轨道的正熵足以使例外乘数少于任意正幂

设 $T(y)=10y\bmod1$，在圆周上取 $X=\bigcap_{N\ge0}\overline{\{T^n x:n\ge N\}}$。令 $E_x(w)$ 为十进制展开中只有限次出现固定非空词 $w$ 的正整数倍数，即被考察的小数是 $mx$。假如 $T|_X$ 有正拓扑熵，则对每个 $\eta>0$ 都有
$$
\lim_{H\to\infty}\frac{\sup_{a\ge1}\#(E_x(w)\cap[a,a+H))}{H^\eta}=0. \tag{1}
$$
例如取 $H=10^r$、$\eta=\log_{10}9$ 即可得到所问估计。下证是 Lindenstrauss–Meiri–Peres 定理 1.7 对移动乘数区间的应用，本文给出所需的频率估计。它不要求 $x$ 对任何特定测度是典型点。对 $\sqrt2$，验证正熵这一前提仍是缺口。[Lindenstrauss–Meiri–Peres 原文，第 875 页](https://arxiv.org/pdf/math/9905213#page=5)

## 从许多例外构造一列测度

由变分原理和遍历分解，$X$ 支持一个 $T$-不变遍历正熵概率测度 $\mu$。设 (1) 失败，则有 $0<\eta\le1$、$c>0$、$H_j\to\infty$ 和例外集合 $S_j\subset[a_j,a_j+H_j)$，且 $|S_j|\ge c H_j^\eta$。对 $m\in S_j$，集 $mX\bmod1$ 与词 $w$ 对应的十进制开区间 $I_w$ 不交。否则由连续性与聚点的定义，$mT^n x$ 任意晚都能进入该开区间，从而 $mx$ 无穷次出现 $w$。使用开区间也处理了端点的小数表示问题。

下证对任意这样的整数集合 $S_j$ 及任意 $T$-不变遍历正熵测度 $\mu$，均有
$$
\frac1{|S_j|}\sum_{m\in S_j}|\widehat\mu(hm)|^2\longrightarrow0
\qquad(0\ne h\in\mathbb Z). \tag{2}
$$
于是 $|S_j|^{-1}\sum_{m\in S_j}(y\mapsto my)_*\mu$ 的每个非零傅里叶系数都由 Cauchy–Schwarz 趋于零，总质量恒为 1。这些测度弱收敛到圆周的均匀概率测度。取一个非负、支集包含在 $I_w$ 中且积分严格为正的连续函数，左边各测度对它的积分恒为零，矛盾。

## 移动频段上的估计

先令 $\mu$ 遍历且 $h_\mu(T)>(1-\eta)\log10$，取 $1-\eta<s<h_\mu(T)/\log10$。给定任意 $\delta>0$，Shannon–McMillan–Breiman 定理用于十进制生成分割，给出一个质量至少 $1-\delta$ 的集合，其上每点从共同的某个 $k_0$ 起，每个包含它的半开 $k$ 位柱的质量均至多 $10^{-ks}$。把 $\mu$ 限制于该集，所得子测度 $\nu$ 满足 $\nu(J)\le C_\delta |J|^s$，因为任意短弧至多交有界个长度与它可比的十进制柱。遍历正熵测度无原子。

对任一长 $L$ 的连续整数频段 $B$，一致地有
$$
\sum_{k\in B}|\widehat\nu(k)|^2\ll_{\nu,s} L^{1-s}.
$$
取 $M=2L$ 的 Fejér 核 $F_M$，将其三角形傅里叶权重平移至 $B$ 的中点附近，使 $B$ 上所有权重至少为 $1/2$。加权平方和等于对 $\nu\times\nu$ 积分的调制核，故上界为 $\iint F_M(y-z)\,d\nu(y)d\nu(z)$ 乘常数。这里平移中心只引入绝对值为 1 的因子。用 $F_M(t)\ll\min(M,(M\|t\|^2)^{-1})$，在 $\|t\|\le1/M$ 内及其外的二倍环带分别求和，得 $O(M^{1-s})$。取 $B$ 包含所有 $hm$，其长至多 $|h|H_j+1$；$h\ne0$ 保证这些整数互异。于是
$$
\frac1{|S_j|}\sum_{m\in S_j}|\widehat\mu(hm)|^2
 \ll_{\nu,s,h,c} H_j^{1-s-\eta}+2\delta^2.
$$
先令 $j\to\infty$，再令 $\delta\to0$，得到 (2)。

## 从高熵推广到任意正熵

在 $T$-不变概率测度中，令 $\mathcal C$ 由对每个非零整数 $h$ 都满足 (2) 的测度组成。若 $\mu*\mu\in\mathcal C$，则 $\widehat{\mu*\mu}=\widehat\mu^2$，由 Cauchy–Schwarz 得 $\mu\in\mathcal C$。若几乎每个遍历分量都在 $\mathcal C$，则 Jensen 不等式和支配收敛给出原测度也在 $\mathcal C$。上一节证明了熵大于 $(1-\eta)\log10$ 的遍历测度都在 $\mathcal C$。这三条正是定理 1.7 的前提，它推出所有遍历正熵测度都在 $\mathcal C$，从而完成 (1)。这一应用保留了 $a_j$ 任意移动的量词。[原定理](https://arxiv.org/pdf/math/9905213#page=5)

## 与代数性的距离

正熵是指数级的词复杂度条件。若 $\sqrt2$ 在某列区间有至少 $c9^r$ 个例外，则由 (1)，其十进制尾数聚点集必为零熵。Adamczewski–Bugeaud 对代数无理数证明的 $p(k)/k\to\infty$ 与零熵仍相容，单靠这一不等式无法验证这里所需的假设。本页为纸面证明；项目中单独形式化了适用于零熵情形的一个具体充分条件，即出现一对无理聚点 $y,\{2y\}$。[代数数词复杂度原文](https://annals.math.princeton.edu/2007/165-2/p04) · [双倍聚点判据及 Lean 核验](doubled-exceptions.md)
