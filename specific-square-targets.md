# 复制真实平方根尾部需要多高的二次无理数

固定 $X=10^L$、$A=\lfloor X\sqrt2\rfloor$ 和 $\theta_L=X\sqrt2-A$。对 $z\in\mathbb Q(\sqrt2)$ 定义**坐标高度**
$$
 H(z)=\min_{z=(p+v\sqrt2)/w}\max(|p|,|v|,w),\qquad p,v\in\mathbb Z,\quad w\in\mathbb Z_{>0}.
$$
这对应同时除去三个坐标的公因子。它与用本原最小多项式系数定义的高度是不同的测量方式。以下均可要求候选为真二次无理数，即 $v\ne0$。

## 对每个充分大的真实截点都成立的相变

固定 $\tau>0$。令 $H_L(\tau)$ 是所有 $z\in(0,1)\cap\mathbb Q(\sqrt2)$ 中满足 $0<|z-\theta_L|\le X^{-\tau}$ 的最小坐标高度。则
$$
 \lim_{L\to\infty}\frac{\log H_L(\tau)}{\log X}
 =\begin{cases}\tau/3,&0<\tau\le3,\\(\tau-1)/2,&\tau\ge3.\end{cases} \tag{1}
$$
当 $\tau\ge3$ 时还有 $H_L(\tau)\asymp X^{(\tau-1)/2}$。要求逐位复制真实尾部接下来的 $\lfloor\tau L\rfloor$ 位，且始终要求 $z\ne\theta_L$，得到同一极限及同一大精度常数倍估计。若允许取真尾本身，极限变为 $\min(\tau/3,1)$，因为真尾的既约表示为 $-A+X\sqrt2$，坐标高度 $\asymp X$。

**指定平方值。** $3(A+\theta_L)^2=6X^2$，且在 $0<z<1$ 内，
$$ |3(A+z)^2-6X^2|=3|z-\theta_L|(2A+z+\theta_L)\asymp X|z-\theta_L|.$$
因此使这个误差小于任意指定的正常数（例如 $1/3$）所需的最小高度为 $10^{L/3+o(L)}$。候选同时可以精确复制接下来的 $L$ 个真数字并满足平方误差界，只须按下面的证明将允许的距离再缩小 $X^{-\epsilon}$，最后令 $\epsilon\downarrow0$。若这 $L$ 个真数字只写 1、4，则同一候选的这 $L$ 位也只写 1、4。本结论没有对候选的无限后缀施加字母表约束。[指定平方值与首个不合法数字](binary-tail-phase-tests.md#还差的条件)

## 小高度时分母中哪些因子有效

令 $w_{\rm out}$ 是 $w$ 的素于 10 的部分。给定 $C>0$、$0<\gamma<1$ 和 $\epsilon>0$，对所有充分大的 $L$、全部整数 $1\le w\le X^C$、$|v|\le X^{1-\gamma}$，有
$$
 \|(wX-v)\sqrt2\|\;w_{\rm out}\max(1,|v|)\ \ge\ X^{-\epsilon}. \tag{2}
$$
取最近整数 $m$。若 $v\ne0$，用整数向量 $(wX,m,v)$，在无穷位用独立线性式 $\sqrt2 x_1-x_2-\sqrt2 x_3,x_1,x_3$，在 2、5 两处用三个坐标。各处形式绝对值之积至多是 (2) 左侧，因为 $wX$ 的两个有限处因子去掉了全部 $X$ 和 $w$ 中的 2、5 因子。坐标最大范数为 $O(X^{C+1})$。若 (2) 对无穷多个 $L$ 失败，多处子空间定理使某条固定非零有理关系 $a wX+b m+c v=0$ 沿子列成立。除以 $wX$，由 $v/(wX)\to0$ 及 $m/(wX)\to\sqrt2$ 得 $a+b\sqrt2=0$，故 $a=b=0$，再由 $v\ne0$ 得 $c=0$，矛盾。$v=0$ 时删去第三个坐标，完全相同的二维论证给 $\|wX\sqrt2\|w_{\rm out}\ge X^{-\epsilon}$。子空间定理用的是固定的线性式，允许整数坐标有公因子：除去公因子时，各处绝对值乘积只会减小，而右端最大范数的负幂只会增大。[Schlickewei 原论文](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [项目原有小高度多项式分离](smooth-base-algebraic-digits.md)

若 $z=(p+v\sqrt2)/w$ 是精度 $X^{-\tau}$ 的候选，取 $m=wA+p$，便有 $|(wX-v)\sqrt2-m|\le wX^{-\tau}$。高度 $H\le X^{1-\gamma}$ 的每个候选因此必须满足
$$ w\,w_{\rm out}\max(1,|v|)\ge X^{\tau-\epsilon} . \tag{3}$$
因左侧至多 $H^3$，这证明了 (1) 在 $0<\tau\le3$ 的下界。额外限制 $w$ 只含 2、5 因子时左侧至多 $H^2$，得到更强的必要高度，在 $\tau=1$ 时至少为 $10^{L/2-o(L)}$。

## 为每个大截点构造上界

固定 $0<\lambda<1$，令 $B=\lfloor X^\lambda\rfloor$。把 $(B+1)^2$ 个小数部分 $\{iX\sqrt2-j\sqrt2\}$（$0\le i,j\le B$）放入 $B^2$ 个等长盒子。两点落入同一盒，存在 $(w,v)\ne(0,0)$，$|w|,|v|\le B$，使
$$\|(wX-v)\sqrt2\|\le B^{-2}.$$
若 $w=0$，则 $\|v\sqrt2\|\ge1/(4|v|)$，与之冲突。可整体换号使 $w>0$。若 $v=0$，(2) 的二维版本给 $w_{\rm out}\ge B^2X^{-\epsilon}>B$，其中固定 $\epsilon$ 取得足够小。故 $v\ne0$。再次用 (2)，得到 $w_{\rm out}|v|\ge B^2X^{-\epsilon}$，特别是 $w\ge B X^{-\epsilon}$。取最近整数 $m$ 和 $p=m-wA$，则 $|p|\ll B$，且
$$ 0<|\theta_L-(p+v\sqrt2)/w|\le X^\epsilon B^{-3} .$$
非零性来自 $wX-v\ne0$ 和 $\sqrt2$ 无理。用 (2) 取 $w=1,v=0$ 可知真尾到 $0,1$ 的距离至少 $X^{-\epsilon}$，所以所造候选属于 $(0,1)$。对 $\tau<3$ 任取 $\lambda>\tau/3$ 并使 $\epsilon<3\lambda-\tau$ 即得上界。若还要保证接下来的 $n=\lfloor\tau L\rfloor$ 位逐位一致，真尾距该十进网格最近端点为 $10^{-n}\|10^{L+n}\sqrt2\|\ge X^{-\tau-o(1)}$，故同一严格余量已足够。

## 高精度时的 Pell 上下界

任取非真尾候选，令 $b=wX-v$、$m=wA+p$。当 $z\ne\theta_L$ 时 $(m,b)\ne(0,0)$，整数 $m^2-2b^2$ 非零。因此
$$
 |z-\theta_L|=\frac{|m^2-2b^2|}{w|m+b\sqrt2|}\gg\frac1{H^2 X} .\tag{4}
$$
这里 $|m|+|b|\ll HX$。反向给定实数 $B\ge X$，在 $\sqrt2$ 的连分数收敛分数中取分母 $2BX\le b\ll BX$、分子为 $m$ 的一个。偶、奇收敛分母各自的相邻比有绝对上界，因此可预定 $b\sqrt2-m$ 的符号，且 $0<|b\sqrt2-m|\le 1/b$。

取 $w$ 为 $b/X$ 的最近整数，并令 $v=wX-b$。若 $v=0$，将 $w$ 加 1 并重算 $v$。总有 $w\asymp B$ 和 $0<|v|\le X$。再置 $p=m-wA$，由 $p=(m-b\sqrt2)+w\theta_L-v\sqrt2$ 知 $|p|\ll B$。所得真二次 $z=(p+v\sqrt2)/w$ 有 $H(z)\ll B$、$0<|z-\theta_L|\ll 1/(B^2 X)$，符号可选。对 $\tau\ge3$ 取 $B=C X^{(\tau-1)/2}\ge X$，以充分大的绝对常数 $C$ 保证误差小于 $X^{-\tau}/2$。需要逐位一致时，取向真尾所在十进制格较远端点的一侧，必有至少半个格宽的余量。结合 (4) 完成证明。

高精度临界高度还有算术指纹。若 $\tau\ge3$、$H\le C X^{(\tau-1)/2}$ 且 $|z-\theta_L|\le X^{-\tau}$，则
$$ 1\le |m^2-2b^2|\ll C^2 .$$
所以达到常数倍最优高度的所有替代根都来自有限组广义 Pell 方程，界与 $L$ 无关。

[Lean 模块](Formal/DecimalBlocks/SpecificSquareTargets.lean)核验从真实平方目标到整数线性式的精确等式、Pell 范数的误差乘积下界，以及小高度障碍和大分母反构造中的误差传递。渐近子空间定理、抽屉构造和收敛分母的选取采用本文证明。

## 任意给定次数的实代数数

上面的两个分支在任意固定实数域中仍有对应的尖锐指数。设 $K\subset\mathbb R$ 的次数为 $d\ge2$，$\alpha\in K$ 是固定无理数，取有理基 $1,\eta_1=\alpha,\eta_2,\ldots,\eta_{d-1}$。以本基的公共分母与各整分子最大值定义坐标高度。基底改变只影响常数因子。令 $X=b^L$，其中整数 $b\ge2$ 固定，$\theta=\{X\alpha\}$。在 $K$ 中选择 $z\ne\theta$ 以误差 $X^{-\tau}$ 逼近 $\theta$，则最低高度的指数为
$$
 \lim\frac{\log H_L(\tau)}{\log X}
 =\begin{cases}\tau/(d+1),&0<\tau\le d+1,\\(\tau-1)/d,&\tau\ge d+1.\end{cases} \tag{5}
$$
逐位复制 $\lfloor\tau L\rfloor$ 个 $b$ 进制数字也有同一指数。这里要求候选在 $K$ 中，不指定它生成几次的子域。取 $K=\mathbb Q(\alpha)$ 即可按原数次数读出 (5)。

**小高度。** 在 (2) 中把 $v\sqrt2$ 换成 $\sum_{i=1}^{d-1}v_i\eta_i$，$w_{\rm out}$ 改为剥去 $b$ 的全部素因子，$\max(1,|v|)$ 换为 $\prod_i\max(1,|v_i|)$。同一不等式成立，条件为 $\max_i|v_i|\le X^{1-\gamma}$。证明删掉本次子列上恒为零的坐标，并令 $m$ 为最近整数。子空间定理同样先迫使一条固定的有理关系。由 $m/(wX)\to\alpha$，其中 $wX,m$ 的两个系数均为零。若余下关系非空，以它消去一个 $v_i$，得到更少的整数坐标，实线性形式中的各 $\eta_i$ 随之换作固定代数数。少乘的 $|v_i|\ge1$ 只会使原假定的异常乘积减小。对剩余维数归纳至二维即产生矛盾。由此小高度的必要代价是 $H^{d+1}\ge X^{\tau-o(1)}$。

反向令 $B=\lfloor X^\lambda\rfloor$、$0<\lambda<1$，对 $w,v_1,\ldots,v_{d-1}$ 的 $[0,B]^d$ 盒作抽屉逼近，误差 $O(B^{-d})$。若 $w=0$，下面的普通实位分离 (6) 给出矛盾。取整体符号使 $w>0$。由上述带有限位的分离下界可知 $w\ge B X^{-\epsilon}$，也迫使每个 $|v_i|\ge B X^{-\epsilon}$（可略调 $\epsilon$ 吸收常数）。除以 $w$ 即得误差 $O(X^\epsilon B^{-(d+1)})$ 和高度 $O(B)$。因 $wX>|v_1|$ 且选取了有理基，误差非零。

**普通实位分离。** 对固定 $C,\epsilon>0$、所有 $0<\max_i|c_i|\le X^C$ 的整数向量，充分大 $L$ 时有
$$ \left\|\sum_i c_i\eta_i\right\|\prod_i\max(1,|c_i|)\ge X^{-\epsilon}.\tag{6}$$
令 $m$ 为最近整数，线性形式 $\ell=-m+\sum c_i\eta_i$ 在任一非零有理向量上非零。对异常序列可固定各 $c_i$ 的非零支集。用实位子空间定理先将异常点置于有限个真有理子空间。若异常子列落在一个维数为 $h$ 的固定有理子空间 $V$，可在其上把 $\ell$ 与 $h-1$ 个原坐标 $c_i$ 配为独立的 $h$ 个线性形式。事实上，若向 $(c_i)$ 的投影在 $V$ 上满秩 $h$，可从这些坐标基中替换一个为 $\ell$。若秩为 $h-1$，则投影核为 $m$ 轴而 $\ell$ 在其上非零。取 $V\cap\mathbb Z^d$ 的一组格基来应用子空间定理，高度变化至多一个常数因子。省去的坐标绝对值至少 1，因此乘积仍异常小。如此降维，最终在有理直线上 $|\ell|$ 为某固定正量的正整倍数，矛盾。

**高精度。** 写候选为 $z=(p+\sum v_i\eta_i)/w$。则 $w(\theta-z)$ 的整数部分由 $w\lfloor X\alpha\rfloor+p$ 给出，非整数系数为 $c_1=wX-v_1$、$c_i=-v_i$（$i\ge2$）。第一系数绝对值为 $O(HX)$，其余为 $O(H)$。在多项式高度范围内由 (6) 得
$$ |\theta-z|\gg X^{-1-\epsilon}H^{-d}.$$
若所有 $c_i=0$ 则误差至少 $1/w$，因为已排除真尾。反向取 $B=X^\lambda$、$\lambda\ge1$。对 $c_1$ 用长度 $\lfloor BX\rfloor$、其余 $c_i$ 用长度 $\lfloor B\rfloor$ 的整数盒作同一抽屉逼近，误差 $O((XB^{d-1})^{-1})$。(6) 迫使 $|c_1|\gg BX^{1-\epsilon}$。正向取号后，以 $w$ 为 $c_1/X$ 的最近整数、$v_1=wX-c_1$，则 $w\gg BX^{-\epsilon}$、$|v_1|\le X/2\le B$。以 $v_i=-c_i$、$p=m-w\lfloor X\alpha\rfloor$ 补全表示（$m$ 为 $\sum c_i\eta_i$ 的最近整数），各坐标至多 $O_K(B)$，且误差 $O(X^{-1+\epsilon} B^{-d})$。有理独立性保证误差非零。必要时，可将 $w$ 改为 $w+1$ 并同时调整 $v_1,p$，保证候选非有理且不改变误差的分子。最后取 $\lambda$ 略大于 $(\tau-1)/d$。二维有限位估计给出真尾到所需进制网格的距离至少 $X^{-\tau-o(1)}$，同样指数也适用于逐位吻合。这证明 (5)。对于 $d>2$，本文只给指数，未取得二次情形的常数倍高精度估计。

## 换一个不含目标数的数域，相变完全消失

固定次数为 $d\ge1$ 的实数域 $K$。若实代数无理数 $\alpha\notin K$，在同一逐位吻合问题中，对每个固定 $\tau>0$ 都有
$$
 \lim_{L\to\infty}\frac{\log H_L(\tau)}{\log X}=\frac{\tau}{d+1}. \tag{7}
$$
候选取 $z\in K\cap(0,1)$，它自动与真尾 $\{X\alpha\}$ 不同。精度 $X^{-\tau}$ 的实距离版本也成立。比如逐位复制 $\sqrt2$ 在第 $L$ 位后的 $6L$ 位，若候选来自 $\mathbb Q(\sqrt3)$，最小高度为 $10^{2L+o(L)}$。若来自 $\mathbb Q(\sqrt2)$ 且排除真尾本身，最小高度为 $\asymp10^{5L/2}$。高精度时，同域内那个确切的解在附近排挤了其他低高度解。

**证明。** 取 $K$ 的有理基 $1,\eta_1,\ldots,\eta_{d-1}$。由于 $\alpha\notin K$，$1,\alpha,\eta_1,\ldots,\eta_{d-1}$ 有理线性无关。特别地，$\ell(x,m,\mathbf v)=x\alpha-m-\sum v_i\eta_i$ 在任何非零有理向量上非零。给定 $C,\epsilon>0$，本次无须 $|v_i|\le X^{1-\gamma}$：当 $1\le w\le X^C$、$|v_i|\le X^C$、$L$ 充分大时，均有
$$
 \left\|wX\alpha-\sum v_i\eta_i\right\|w_{\rm out}\prod_i\max(1,|v_i|)\ge X^{-\epsilon}.\tag{8}
$$
对异常序列取 $x=wX$、$m$ 为最近整数，固定各 $v_i$ 的非零支集。设这些点落在一个固定 $h$ 维有理子空间 $V$（一开始取整个坐标空间）。在无穷位把 $\ell$ 与 $h-1$ 个原坐标 $x,v_i$ 配成 $V$ 上独立的线性形式，选择方法同 (6)。在每个 $p\mid b$ 处，**保留 $x$ 为其中一个线性形式**：因 $x=wX>0$，它在 $V$ 上不恒为零，可用其他原坐标补为 $V$ 对偶空间的基。其他有限位因子绝对值至多 1。因此 $\prod_{p\mid b}|x|_p=w_{\rm out}/x$。无穷位可能选到或省去 $x$，其中各 $|v_i|$ 均为非零整数，故多处乘积总不超过 (8) 左侧。格基换元仅改变固定常数。对子空间 $V$ 使用多处子空间定理，将异常点再降至有限个真子空间。到有理直线时，若向量为 $k$ 倍固定本原方向，其实位误差因子给 $|k|$，有限位所保留的 $x$ 给 $\prod_{p\mid b}|k|_p$，乘积至少为一个固定正量，因为 $|k|\prod_{p\mid b}|k|_p\ge1$ 且 $\ell$ 在该方向非零。矛盾，得到 (8)。

高度 $H$ 的候选若相距至多 $X^{-\tau}$，便有 $H^{d+1}\ge X^{\tau-o(1)}$。对上界沿用小高度分支的 $d$ 维盒构造，这次 $B=\lfloor X^\lambda\rfloor$ 对每个固定 $\lambda>0$ 都可用。$w=0$ 由 (6) 排除（$d=1$ 时两盒点的差直接给 $w\ne0$），(8) 使 $w\gg B X^{-\epsilon}$。得到误差 $O(X^\epsilon B^{-(d+1)})$，令 $\lambda\downarrow\tau/(d+1)$ 即得。精确复制数字仍用真尾的网格端点分离。

以上使用的都是某个事先固定的 $K$，各阈值允许依赖 $K$ 及所选有理基。如果只固定候选的次数、允许它的数域随 $L$ 改变，本页没有给出相同的统一估计。
