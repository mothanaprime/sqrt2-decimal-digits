# 代数数的数位和接近 Gamma 上极限时，各段怎样分配质量？

固定次数 $d\ge2$，记 $a=1/d$。$\kappa_*$ 是由进制、最小多项式首系数及剩余类轨道给出的常数。对一个固定的 $d$ 次实代数无理数，令 $S(N)$ 为前 $N$ 位的数位和。归一化上极限满足
$$ \limsup_{N\to\infty}\frac{S(N)}{(\kappa_* N)^a}\ge c_d,\qquad c_d=\frac1{\Gamma(1+a)}. $$
这其中的 Gamma 比较在加法基理论中有 Stöhr 的经典先例。将它用于原数的算术输入是：在数位和为 $O(N^a)$ 的任一子列上，加权位置测度的每个极限 $\nu$ 均有 $\nu^{*d}\ge\mathbf1_{[0,1]}\,dx$。下文估计接近这个上极限下界时允许的短缺。[数位的卷积支配及 $\kappa_*$](algebraic-digit-convolution-limits.md) · [Stöhr §2，第 44 页](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0194:00000048/full/1250,/0/default.jpg) · [Nathanson 定理 4](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=10)

假设某个 $\delta\ge0$ 满足 $\limsup S(N)/(\kappa_*N)^a\le B=(1+\delta)c_d$。设 $F(t)=\nu([0,t])$。则对任意极限 $\nu$ 和任意 $0<t\le1$ 同时有
$$
 0\le1-\frac{F(t)}{Bt^a}\le
 \left(\Gamma(3-a)\Gamma(1+a)\,[1-(1+\delta)^{-d}]\right)^{1/(2-a)}. \tag{1}
$$
特别地，短缺的相对量为 $O_d(\delta^{d/(2d-1)})$。当 $\delta=0$ 时，真实数位和有全序列渐近 $S(N)\sim c_d(\kappa_* N)^a$，且每个归一化前缀的位置分布都弱收敛到密度 $x^{a-1}/\Gamma(a)$。这描述的是达到上极限下界的条件情形。

**证明。** 全前缀计数上界给 $F(t)\le Bt^a$：先在 $t+\epsilon$ 处使用相对开区间及弱收敛，再令 $\epsilon\downarrow0$；$t=1$ 处由总质量收敛。令 $R$ 支撑在 $[0,1]$，其累计函数为 $Bt^a$。写 $D(t)=Bt^a-F(t)$。因
$$ R^{*d}-\nu^{*d}=(R-\nu)*\sum_{i=0}^{d-1}R^{*i}*\nu^{*(d-1-i)}, $$
各项在 $[0,t]$ 上的质量都是 $D(t-u)$ 对一个正核的积分，均非负。这使用累计函数的比较，即使 $R-\nu$ 是带符号测度也成立。只保留其中的 $R^{*(d-1)}$ 一项，并用 Beta 积分得到它在 $(0,1)$ 上的密度 $(1+\delta)^{d-1}u^{-a}/\Gamma(1-a)$。由于 $R^{*d}([0,t])=(1+\delta)^d t$ 且 $\nu^{*d}([0,t])\ge t$，
$$ \int_0^t D(t-u)\,u^{-a}\,du\le
 \Gamma(1-a)\frac{(1+\delta)^d-1}{(1+\delta)^{d-1}}\,t. $$
记 $\rho=D(t)/(Bt^a)$。在 $0\le u\le\rho t$ 上，$F(t-u)\le F(t)$ 且 $(1-u/t)^a\ge1-u/t$，故被积的 $D(t-u)$ 至少是 $Bt^a(\rho-u/t)$。积分这个三角形得到左端至少 $Bt\rho^{2-a}/((1-a)(2-a))$，整理即得 (1)。令 $\delta=0$ 时每列弱极限相同，由紧性得到全序列结论。相同累积比较也说明上极限若严格小于 $c_d$，则 $R^{*d}([0,1])<1$，与 $\nu^{*d}([0,1])\ge1$ 矛盾。

在实际前缀上，(1) 首先给出对所有大整数 $M$ 的 $\liminf$ 和 $\limsup$ 约束；需要换到 $M=\lfloor tN\rfloor$ 比较相对误差时应有 $tN\to\infty$。有限个开头数位保留其本来的值。[实际平方根的频率偏差与进位](critical-square-root-spectrum.md)
