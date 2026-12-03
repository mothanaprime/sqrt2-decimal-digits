# 超对数窗口中的曲相位估计与一次命中

固定 $\alpha=\sqrt2$，用 $U=(3+2\sqrt2)^6$、$\theta=\log_U10$、$\lambda_h=U^{\{h\theta\}}$。取 $H\le h<2H$，$Q_h=10^h$。存在常数 $c_*>0$、$c_0>0$。当 $H$ 充分大且
$$L\to\infty,\qquad L\le c_* (\log H)^{3/2}/\sqrt{\log\log H},$$
至少 $c_0 H$ 个不同尺度各有一个 $1\le r\le L$ 和 $1\le\ell<Q_h$ 满足
$$\ell\equiv1\pmod {10},\qquad \|(10^{h+r}+\ell)\sqrt2\|\le 1/(Q_h L).$$
因此原中心 $k=Q_h-\ell$ 还可指定为末位 9。下面给出直接的一、二阶矩证明。

## 在连续相位与实际尺度之间转移傅里叶模式

写 $e(x)=\exp(2\pi i x)$。对任意固定 $B,D>0$，适当减小 $c_*=c_*(B,D)$ 后，一致于 $|a|\le L^B10^L$，
$$
\left|H^{-1}\sum_{h=H}^{2H-1}e(a\lambda_h)-
\int_1^Ue(at)\frac{dt}{t\log U}\right|\ll L^{-D}. \tag{1}
$$
若 $L=(\log H)^{1+\delta}$、$0<\delta<1/2$ 固定，则每个固定 $B,D$ 都成立，无须小常数限制。已有两对数下界给 $\|q\theta\|\gg q^{-A}$，以及区间差异度 $D_H\ll H^{-\sigma}$。[旋转差异度与 Pell 坐标](fixed-h-critical-poisson.md) 当 $|a|\le H^{\sigma/2}$ 时，函数 $s\mapsto e(aU^s)$ 在 $[0,1]$ 上的全变差 $O_U(1+|a|)$，差异度足以证明 (1)。

对其余振幅，取不超过 $H^{1/3}$ 的最大收敛分母 $d$ 和其前一分母 $q$。有 $H^\epsilon\ll d\le H^{1/3}$（取下一分母和两对数下界），以及 $(2d)^{-1}<|q\theta-p|<d^{-1}$。按 $h\bmod q$ 分组，把每条数列按 $\{h\theta\}$ 过零的位置切开。每段长度 $O(d)$，全段长度 $\asymp d$，段数总计 $O(H/d+q)$。段中相位是 $e(A\exp(\beta x))$，$|\beta|=|q\theta-p|\log U\asymp d^{-1}$。取整数 $N\asymp d$ 足以容纳一段（例如 $N=\lceil |q\theta-p|^{-1}\rceil+1$），平移横坐标即可写在 $(N,N']\subset(N,2N]$ 上，且 $|A|\asymp_U |a|$。以下估计一致于不完整段。

### 给随窗口增长的求导阶数保留一致常数

令 $u=\log|A|/\log N$。这里 $u\ge u_0>0$、$u=O((\log N)^{1/2})$，且 $0<c_1\le |\beta|N\le c_2$。我们有
$$
\sup_{N<N'\le2N}\left|\sum_{N<x\le N'}e(A\exp(\beta x))\right|
   \ll N\exp\{-c\log N/(1+u)^2\}. \tag{2}
$$
采用 Montgomery–Vaughan《Multiplicative Number Theory III》作者稿中第 24.12 定理给出的多导数形式。其证明从第 24.5、24.11 定理导出常数对阶数一致的估计。已有经典来源包括 Korobov 对三角和的工作。[Montgomery–Vaughan，定理 24.12，书内页 61–62](https://personal.science.psu.edu/rcv4/571s25/Vol3.pdf) · [Korobov，1958](https://www.mathnet.ru/eng/rm7458)

当 $u\ge10$ 时设 $K=\lceil3u\rceil$、$P=\lfloor N^{1/4}\rfloor$、$R=N^{1/16}$。对 $f(x)=A\exp(\beta x)$，$1\le j\le K+1$ 和定理所需扩展区间 $[N-3P^2,2N+4P^2]$，直接微分给
$$N^{u-1.01j}\le |f^{(j)}(x)|/j!\le N^{u-0.99j}.$$
这里使用 $\log(K+1)=o(\log N)$ 与 $|\beta|N\asymp1$；界对全部这些阶数同时成立。最高阶的上界满足 $(2P)^{-2(K+1)}R^{-1}$ 的泰勒余项要求，因为 $u\le K/3$，且最终 $2P\le N^{0.26}$。

对 $1.2u\le j\le1.5u$ 的整数阶数，置 $t=|f^{(j)}(n)|/j!$。取 $q_j=\lfloor1/t\rfloor$ 及按导数符号选择的分子 $\pm1$，得到误差至多 $q_j^{-2}$ 的既约逼近。因 $N^{0.15j}\le1/t\le N^{0.35j}$，可以统一取 $R_j=P^{j/25}$，使 $R_j\le q_j\le P^{2j}/R_j$。此处只需 $N$ 充分大从而 $N^{0.24}\le P\le N^{0.25}$，取整带来的常因子可被左侧间距吸收。这样的阶数至少 $0.3u-1\ge0.2u\ge K/25$ 个。对其余 $2\le j\le K$，取 $R_j=q_j=1$、分子取最近整数。第 24.12 定理现在给出
$$ |S|\ll N P^{-c/K^2}+N R^{-1/2},$$
其中 $c>0$ 与隐常数独立于 $K$。这个一致性对 $u\to\infty$ 至关重要。

当 $u_0\le u<10$ 时用固定 12 阶导数判据，有 $|f^{(12)}|\asymp N^{u-12}$。若段长不超过 $N^{1-\epsilon_0}$，用段长本身估计。其余取 $0<\epsilon_0<\min(u_0/24,1/4)$，则 $|f^{(12)}|(N'-N)^{12}\gg N^{u_0/2}$，导数判据中各项均给固定次幂节省。[Arias de Reyna 的显式导数判据](https://arxiv.org/abs/2407.02094) 两种情形合证 (2)。

因 $q d\le H^{2/3}$，所有段加总后除以 $H$ 至多为 $O(\exp(-c(\log H)^3/(\log H+L)^2))$。连续积分经分部积分为 $O(1/|a|)$。在 (1) 给定的上端，取 $c_*$ 足够小使该误差小于 $L^{-D}$，即得所需传递。这里求的是单个叠加后的实频率，频率之间的差近零自动归入低振幅情形。

## 一次命中的光滑下界

写 $t_r=10^r\lambda$、$X=\{t_r/10\}$、$Y=\{\alpha t_r\}$。取 $0\le\chi\le1$ 光滑支撑在 $(0.04,0.06)$，在 $[0.045,0.055]$ 上为 1。另取光滑圆周函数 $0\le\psi_v\le1$，在 $\|z\|\le v/2$ 上为 1，支撑于 $\|z\|<v$；它由一个固定光滑紧支撑函数按 $v$ 缩放再周期化。设
$$v=1/(2UL),\qquad K_v(X,Y)=\chi(X)\psi_v(Y+\alpha(1-10X)).$$
按第一坐标作周期延拓，因 $\chi$ 在两端为零而光滑。若 $K_v(X,Y)>0$，取 $b=10\lfloor t_r/10\rfloor+1$，则 $0.4<b-t_r<0.6$ 且 $\|b\alpha\|<v$。前篇的精确逆 Pell 公式使这一种子转换为 $0<\ell<Q_h$、$\ell\equiv1\pmod {10}$ 的实际命中，且 $Q_h\|(10^{h+r}+\ell)\alpha\|\le Uv<1/L$。该核让一条斜带的宽度仅在误差方向缩小，保留 $\asymp v$ 的面积。

令 $T=\sum_{1\le r\le L}K_v(\{10^r\lambda/10\},\{\alpha10^r\lambda\})$，先对 $d\nu=d\lambda/(\lambda\log U)$ 积分。用 $0.45<b-t_r<0.55$ 且 $\|b\alpha\|\le v/2$ 的种子给各项下界。逐行的未加权积分为 $c_Uv+O_U((r+1)10^{-r})$，$c_U>0$；理由是在每个完整的长度 $0.1\cdot10^{-r}$ 区间上核为 1，对 $b\equiv1\pmod{10}$ 的种子使用有界偏商旋转的区间计数误差。在此等式中计的是这些种子区间的指示量；$\nu$ 的密度在 $[1,U]$ 上有固定正下界。只对 $L/2<r\le L$ 求和即得 $\int T d\nu\gg1$。

上界用 $0.4<b-t_r<0.6$、$\|b\alpha\|<v$ 的区间指示量 $F_r$。其一阶积分 $\ll v$，两行相距 $g>0$ 的积分满足
$$\int F_iF_{i+g}\,d\nu\ll v^2+v(g+1)10^{-g}.$$
证明与前篇积分估计 (2)、(3) 相同，此处窗口中心不用共轭修正，即令该区间平移系数为零。具体地，每个前行的支撑区间长 $O(10^{-i})$，共 $O_U(v10^i)$ 个；在每段上后行的未加权积分等于其长度乘 $O(v)$ 加 $O_U((g+1)10^{-i-g})$。非负性及 $d\nu/d\lambda$ 有界给出上式。故 $\int T^2d\nu\ll Lv+L^2v^2=O(1)$。[连续相位积分估计](fixed-h-critical-poisson.md)

截取 $K_v$ 双坐标中绝对值不超过 $M=\lceil L^{10}\rceil$ 的频率。逐坐标最多分部积分四次给傅里叶系数上界 $O_U(L^8(1+|m|)^{-4}(1+|n|)^{-4})$，所以截断在一致范数中的误差为 $O_U(L^8M^{-3})$。每个保留系数的绝对值本身至多 1。单个核或两核的乘积的傅里叶有限和至多使用 $O(M^4)$ 项，每个实际频率满足 $|a|\ll_U M10^L$。在 (1) 中用 $B=12,D=48$，即可将 $T,T^2$ 各自的 $\nu$ 平均换作真实整数尺度的平均，误差均为 $o(1)$。最后用有限 Cauchy–Schwarz 不等式，
$$\frac{\#\{h:T(\lambda_h)>0\}}H
\ge\frac{(H^{-1}\sum_h T(\lambda_h))^2}{H^{-1}\sum_h T(\lambda_h)^2}\gg1.$$
此结论不要求识别泊松参数，也不需剔除同一中心在两行重复的可能性。[Lean 的参数、倒数逼近与一次命中不等式](Formal/DecimalBlocks/FixedHSuperlogCover.lean)

## 窗口继续增大时仍有多少真实尺度

上述一次命中结论还容许端点前的常数任意固定。更一般地，设 $L\to\infty$ 且 $\log L=o(\log H)$。有绝对常数 $c>0$，记
$$M=\min\left(L,\left\lfloor c(\log H)^{3/2}/\sqrt{\log L}\right\rfloor\right).$$
在完整窗口 $1\le r\le L$ 和原半径 $1/(Q_h L)$，有命中的尺度比例至少为 $\gg M/L$。证明只使用头 $M$ 行，但每行的核仍取 $v=1/(2UL)$。此时 $M/\log L\to\infty$。对 $M/2<r\le M$ 求种子区间积分，误差之和 $O_U(M10^{-M/2})=o(M/L)$，故一阶矩下界 $\gg M/L$。连续二阶矩上界为 $O(M/L+(M/L)^2)=O(M/L)$。

傅里叶次数仍截到 $L^{10}$，实际使用的最大振幅只有 $O_U(L^{10}10^M)$。小振幅的误差 $H^{-\sigma/2}$ 对 $L$ 的每个固定负幂都更小；大振幅的消去指数满足
$$\frac{c_1(\log H)^3}{(\log H+M+10\log L)^2}\ge 60\log L$$
对充分大的 $H$ 成立，只需让 $c$ 足够小。这是因为 $\log H/(\log L)\to\infty$ 并且 $M^2\le c^2(\log H)^3/\log L$。因此两阶矩传递误差仍可取 $o(M/L)$。有限二阶矩不等式给下界。

特别地，对任意固定 $C>0$，若 $L\sim C(\log H)^{3/2}/\sqrt{\log\log H}$，则 $M/L$ 有正下界（可依赖 $C$）。更长的 $L=\lfloor\exp((\log H)^\beta)\rfloor$、$0<\beta<1$ 仍保证每个区间里至少 $H^{1-o(1)}$ 个不同尺度达到 $1/(Q_h L)$，这些见证均满足 $r\le M$。所有结论也一致于将 $[H,2H)$ 换成整数段 $[S,S+H)$、$S\ge H$。
