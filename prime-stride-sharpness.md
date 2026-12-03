# 任意多个固定移位上，近有理分母的临界指数可达

固定 $m\ge2$ 和正整数 $t_1,\ldots,t_m$（特别是互异的 $10^{h_j}$）。令 $\rho_m=(m-1)/(m+1)$。对任意 $\epsilon>0$，存在无穷多个 $N=10^k$ 和相应的**有理数** $x\in[0,1)$，使每个 $j$ 都有整数 $p_j$、$1\le s_j\le N^{\rho_m+\epsilon}$，且
$$ |p_j-s_j(t_jx-\sqrt2)|<1/N. $$
如需 $(p_j,s_j)=1$，同时约分即可。因此任何仅用固定移位和可变 $x$ 的下界，都不能把分母的幂指数提高到 $\rho_m$ 以上。在固定的三个移位上该指数为 $1/2$；固定四个移位为 $3/5$。构造中的 $x$ 随尺度变化。

## 把 Pell 分母分成互素且对数大小相近的若干份

取 $\eta=3+2\sqrt2$，写 $\eta^u=A_u+B_u\sqrt2$。固定一个小参数 $\theta>0$。用若干小素数的乘积作为 $K$，使 $\varphi(K)/K<\theta/4$；这是欧拉乘积 $\prod_{p\le y}(1-1/p)\to0$ 的直接推论。下文先固定 $K$，再令 $h\to\infty$。

令 $\lambda=\eta^h$、$D=B_{Kh}$，对 $d\mid K$ 定义
$$ C_1=B_h,\qquad C_d=\lambda^{-\varphi(d)}\Phi_d(\lambda^2)\quad(d>1). $$
这里 $\Phi_d$ 是第 $d$ 个圆分多项式。所有 $C_d$ 都是正有理整数。$C_1$ 是原来的根号坐标；对 $d>1$，$\lambda$ 是整单位，所以 $C_d$ 是代数整数。非平凡共轭将 $\lambda$ 变为 $\lambda^{-1}$，$X^{\varphi(d)}\Phi_d(X^{-1})=\Phi_d(X)$ 说明 $C_d$ 不变，故 $C_d\in\mathbb Z$。正性来自 $\lambda^2>1$，非实根成共轭对，可能的实根 $-1$ 也给出正因子。由 $X^K-1=\prod_{d\mid K}\Phi_d(X)$ 得
$$ \prod_{d\mid K}C_d=B_h\,\lambda^{-(K-1)}\frac{\lambda^{2K}-1}{\lambda^2-1}=B_{Kh}=D. $$
最后一步正好用到 $B_h=(\lambda-\lambda^{-1})/(2\sqrt2)$。当 $K$ 固定时，$\log D=Kh\log\eta+O(1)$，$\log C_1=h\log\eta+O(1)$；对 $d>1$，首一性给 $\log C_d=h\varphi(d)\log\eta+o_K(1)$。每个 $d\mid K$ 都有 $\varphi(d)\le\varphi(K)$。

不同 $C_d$ 的公共素因子只可能整除 $2K$。事实上，取 $\ell\nmid 2K$ 并在 $\mathbb Z[\sqrt2]$ 的任一特征 $\ell$ 的剩余域中约化。若 $\ell\mid C_d$ 且 $d>1$，则 $\lambda^2$ 是 $\Phi_d$ 的根。若 $\ell\mid C_1$，则 $\lambda^2-1=2\sqrt2\,\lambda B_h$ 给出 $\lambda^2=1$。这些多项式不能共享根，因为它们的积 $X^K-1$ 在该特征下可分。

设 $\mathcal B$ 为整除 $2K\prod_j t_j$ 的固定素数集，置 $M=\prod_{\ell\in\mathcal B}\ell^{1+v_\ell(B_K)}$。在有限环 $(\mathbb Z/M\mathbb Z)[\sqrt2]$ 中，$\eta$ 是单位，设其阶为 $a$。只取 $h\equiv1\pmod a$。则 $\eta^{Kh}\equiv\eta^K\bmod M$，逐坐标有 $B_{Kh}\equiv B_K\bmod M$，故每个 $\ell\in\mathcal B$ 在 $D$ 中的赋值恰为 $v_\ell(B_K)$。从每个 $C_d$ 去掉这些素数的全部幂，得到 $C'_d$ 两两互素，均与所有 $t_j$ 互素，其乘积为 $D/C$，其中 $C=\prod_{\ell\in\mathcal B}\ell^{v_\ell(B_K)}$ 是常数。

将所有 $C'_d$ 分入 $m$ 篮，每次放入当前对数总和最小的篮。任一步的最大与最小篮重之差都不超过最大单项重。于是各篮乘积 $L_j$ 满足
$$ \log L_j\ge(\log D-\log C)/m-\max_{d\mid K}\log C'_d\ge (1/m-\theta)\log D $$
对充分大 $h$ 成立。篮子互素，且 $\prod_j L_j\mid D$。

## 一个分子同时适配所有移位

置 $A=A_{Kh}$。取 $0\le X<D$，由中国剩余定理同时满足 $t_j X\equiv A\pmod {L_j}$。令
$$ x=X/D,\qquad s_j=D/L_j,\qquad p_j=(t_jX-A)/L_j. $$
每个 $s_j\le D^{1-1/m+\theta}$。由 $A^2-2D^2=1$ 有
$$ |p_j-s_j(t_jx-\sqrt2)|=s_j\left|A/D-\sqrt2\right|
 =\frac{s_j}{D(A+\sqrt2 D)}<D^{-1-1/m+\theta}. $$
取 $N=10^{\lfloor(1+1/m-\theta)\log_{10}D\rfloor}$，即给所求严格误差。对 $D\to\infty$ 有
$$ s_j\ll N^{(1-1/m+\theta)/(1+1/m-\theta)}. $$
取充分小的 $\theta$ 并吸收常系数，右边小于 $N^{\rho_m+\epsilon}$。十进制尺度无界，故可选取无穷多个互异 $N$。再让 $\epsilon$ 沿对角子列趋零，还可写成 $s_j\le N^{\rho_m+o(1)}$。

四个移位甚至允许去掉指数里的 $\epsilon$。固定 $K=840$，将其全部正因数分入如下四篮：

| 篮 | 因数 $d$ |
|---|---|
| 1 | 840, 60, 6 |
| 2 | 420, 280, 40, 4 |
| 3 | 210, 168, 140, 105, 42, 14 |
| 4 | 120, 84, 70, 56, 35, 28, 21, 30, 24, 20, 15, 7, 12, 10, 8, 5, 3, 2, 1 |

用 $\varphi(1)=1$，每篮的 $\sum_d\varphi(d)$ 恰为 210。上面的固定坏素数估值保证清理每篮仅改变常数倍，所以 $L_j\asymp D^{1/4}$，$s_j\ll D^{3/4}$、误差 $\ll D^{-5/4}$。取 $N$ 为充分小固定常数倍 $D^{5/4}$ 以下最近的十次幂，便得到 $s_j\ll N^{3/5}$。常数可依赖这四个移位。
