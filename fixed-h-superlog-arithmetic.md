# 超对数窗口的离散相位傅里叶估计

设 $U>1$，$\theta$ 为满足 $\|q\theta\|\ge c_0q^{-A}$（所有正整数 $q$）的无理数，固定 $A\ge1$。令 $e(x)=\exp(2\pi i x)$，$x_h=\{u+h\theta\}$。对任意初相 $u$、区间 $J\subset[0,1]$ 及任意足够大的 $H$，有
$$
\sup_{|\xi|\le \exp R}\left|
 {1\over H}\sum_{h=0}^{H-1}{\bf1}_J(x_h)e(\xi U^{x_h})-
 \int_J e(\xi U^t)\,dt\right|
 \ \ll\ H^{-c_1}+\exp\!\left(-c_2{(\log H)^3\over R^2}\right).
\tag{1}
$$
这里可取 $\log H\le R=o((\log H)^{3/2})$，正数 $c_1,c_2$ 及隐常数只依赖 $U,c_0,A$。特别地，对任何固定 $0<\delta<1/2$、$R=O((\log H)^{1+\delta})$，误差比每个 $(\log H)^{-D}$ 都小。更一般地，这对 $R=o((\log H)^{3/2}/\sqrt{\log\log H})$ 成立。任意连续 $H$ 个整数尺度只改变初相。

## 低频与等差分解

有限型给出旋转在任意上述 $H$ 项上的区间差异度 $O(H^{-\sigma})$，某个 $\sigma>0$。例如取不超过 $\sqrt H$ 的最大收敛分母 $s$，则下一分母超过 $\sqrt H$，故 $s\gg H^{1/(2A)}$。在长 $s$ 的整块内旋转点与一个平移的等分网逐点相距不超过 $1/s$。余块少于 $s$ 项，故差异度 $O(1/s+s/H)$。于是对 $|\xi|\le H^{\sigma/2}$，分部积分给 (1) 左侧为 $O_U((1+|\xi|)H^{-\sigma})=O_U(H^{-\sigma/2})$。端点处的阶跃只带来同一差异度误差。

对于另一范围 $H^{\sigma/2}<|\xi|\le e^R$，取固定 $0<\varepsilon<\min(\sigma,1)/(20(A+1))$。由 Dirichlet 抽屉法取 $1\le q\le H^\varepsilon$ 使 $\beta=\|q\theta\|\ll H^{-\varepsilon}$，再用有限型得 $\beta\ge c_0 H^{-A\varepsilon}$。置整数 $X=\lfloor\beta^{-1}\rfloor$；大 $H$ 时，
$$H^{\varepsilon}/O(1)\le X\le c_0^{-1} H^{A\varepsilon},\qquad X^4\le H^{\sigma/2}<|\xi|,\qquad qX\le H.$$
按 $h\bmod q$ 分组。每组内部把步数每 $X$ 项切块，最后一段可短于 $X$。全体块数至多 $H/X+q$。在每块内，分数部分可按 $+\beta$ 或 $-\beta$ 行进，至多跨一次整数。再要求 $x_h\in J$，块被切为有界个整数区间。在每个区间使用一个整数平移，把步数写成 $y\in[X,2X]$ 的整数。于是相位恰是
$$ f(y)=\xi C_0\exp(dy), \quad d=\pm\beta\log U,\quad
 1\le |f(y)|/|\xi|\le U.$$
对整数端点之间的实数也成立，因为此段连续且无跨整数。单整数区间可用同一公式或以平凡界 1 计。

## 增长阶导数的统一输入

使用 Matomäki、Radziwiłł、Shao、Tao、Teräväinen 的 *Singmaster's conjecture in the interior of Pascal's triangle*，引理 4.1。该引理适用于 $I\subset[X,2X]$，$F\ge X^4$，以及满足下列双侧估计的实光滑函数：
$$ C_*^{-j^3}F\ \le\ {y^j|f^{(j)}(y)|\over j!}\ \le\ C_*^{j^3}F
 \quad(1\le j\le 10\lceil\log F/\log X\rceil+1).$$
如 $(\log C_*)(\log F)^2/(\log X)^3<10^{-3}$，原文给出
$$ \left|\sum_{m\in I\cap\mathbb Z}e(f(m))\right|
 \ll C_* X\exp\!\left(-2^{-18}{(\log X)^3\over(\log F)^2}\right) $$
且隐常数为绝对常数。[期刊原文](https://doi.org/10.1093/qmath/haac006) · [作者存档版本，引理 4.1](https://www.utupub.fi/server/api/core/bitstreams/48ecdd6a-232d-42a0-9d4f-d2b3348ec617/content)

此处取 $F=|\xi|$，并有
$$ {y^j|f^{(j)}(y)|\over j!F}
 ={ |f(y)|\over F}{(y|d|)^j\over j!},\qquad
 (\log U)/2\le y|d|\le 2\log U.$$
取 $C=\max(2,U,2\log U,2/\log U)$、$C_*=C^2$。由 $j!\le2^{j^2}$ 和 $j+j^2\le2j^3$，引理的双侧估计甚至对所有 $j\ge1$ 一致成立。这里没有随导数阶数增长的隐常数。由 $\log X\gg\log H$ 及 $R=o((\log H)^{3/2})$ 可知引理的小量条件满足。对 $O(H/X+q)$ 块求和并除以 $H$，得到 $O(\exp[-c_2(\log H)^3/R^2])$。连续积分 $\int_J e(\xi U^t)dt=O_U(1/|\xi|)$，可由一次分部积分得到。这证明了 (1)。[Lean 的指数相位导数与统一阶数上下界](Formal/DecimalBlocks/FixedHSuperlogArithmetic.lean)

## 有限傅里叶展开的逐项转移

若有限指数多项式 $P(t)=\sum_j c_j e(\omega_j t)$ 满足 $|\omega_j|\le e^R$，那么 $P(U^{x_h})$ 的整数尺度均值同其相位积分之差（也允许乘 $\mathbf1_J$），至多是 (1) 右端乘 $\sum_j|c_j|$。若 $R=O((\log H)^{1+\delta})$、$\delta<1/2$，对任何固定幂次的多对数系数总和均可获得任意多对数幂次的节省。非整实频率和彼此几乎抵消的组合都包含在 (1) 中。

在固定二次无理数 $\alpha$ 和整数底 $B$ 的 Pell 坐标中使用 $\theta=\log_U B$。$B,U$ 乘法独立可由二次域范数验证；对 $q\log B-p\log U$ 应用 [Matveev 两对数下界](https://www.mathnet.ru/eng/im314) 即给有限型。在行号 $r$ 的光滑周期观测中，傅里叶频率形如 $B^r(m+n\alpha)/B$（常数随选用的覆盖环面而定）。只要截断 $m,n$ 于 $L$ 的固定幂，任意固定项数的乘积频率在 $\exp(O(L+\log L))$ 以内。取 $L=(\log H)^{1+\delta}$ 就落在上面的统一范围。低频分部积分保留了相消频率附近的连续主项，高频估计则突破逐个柱集传递的对数限制。

## 不用对数线性形式的无限子列

若只假设 $\theta$ 无理，沿其收敛分母 $M$ 的平方 $H=M^2$，(1) 仍成立；此时估计的常数可以只依赖 $U$。低频 $|\xi|\le M^{1/2}$ 在 $M$ 个长 $M$ 的等分网整块上处理，误差 $O_U(M^{-1/2})$。取紧邻 $M$ 之前的收敛分母 $q$，标准连分数界给 $M\le X=\lfloor1/\|q\theta\|\rfloor\le M+q$。故 $qX\le2H$；高频 $|\xi|\ge X^4$ 沿用前述增长阶估计。

中间范围 $M^{1/2}<F=|\xi|<X^4$ 可用 Heath-Brown 的固定五阶导数估计。每个无跨整数片段都有 $|f^{(5)}|\asymp_U F X^{-5}$。将原文定理 1 用于实际片段的长度 $\le X$，把右侧各正长度幂增至 $X$，如原文推导定理 3 时所做；必要时先将相位取负。该片段的和除以 $X$ 至多为
$$ O_{U,\epsilon}\!\left(X^\epsilon\left[(F/X^5)^{1/20}+X^{-1/20}+F^{-1/50}\right]\right). $$
取 $\epsilon=1/1000$ 即得负幂节省。上述 $O(H/X+q)$ 段的求和保持负幂节省。这样，仅靠旋转的无理性就得到了超对数窗口在一列明确尺度长度上的傅里叶转移。该子列的起始相位仍然任意。[Heath-Brown，定理 1 及其在任意子区间的推导](https://arxiv.org/pdf/1601.04493)
