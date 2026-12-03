# 单侧二重卷积可以用少于 $2/\sqrt\pi$ 的质量覆盖

存在支撑在 $[0,1]$ 的非负可积密度 $f$，使
$$
 f*f\ge \mathbf1_{[0,1]}\quad\text{几乎处处},\qquad
 \int_0^1f(x)\,dx < \frac{2}{\sqrt\pi}-10^{-11}.
$$
基准密度是 $g(x)=(\pi x)^{-1/2}$ 在 $(0,1]$ 上的截断，它的卷积在 $(0,1)$ 恒为 1。下面在 $1/2$ 略左加入一项，再在 1 略左补偿这项的自卷积。所得密度在 $(0,1)$ 内连续，且在 $(0,a)$ 上与 $g$ 完全相同。它的自卷积在整个 $(0,1)$ 上恰好为 $1+r$，余项 $r$ 由式 (2) 下方的等式显式给出。阶梯密度与原点原子合用时可得到更小的总质量。基准核还极小化临界弱 $L^2$ 准范数。[阶梯与原子构造](one-sided-step-convolution.md) · [单侧卷积的 Lorentz 估计](one-sided-convolution-lorentz.md)

## 两个修正核

本节先在整个正半轴取 $g(x)=(\pi x)^{-1/2}$；所有核在负半轴取零，$*$ 表示普通卷积。由 Beta 积分，$g*g=\mathbf1_{(0,\infty)}$。固定
$$
 A=33/4,\qquad \delta=1/256,\qquad
 \rho(t)=e^{-t}\mathbf1_{\{t>0\}},\qquad
 \psi(t)=\delta^{-1}\mathbf1_{(0,\delta)}(t),\qquad \phi=\rho*\psi .
$$
$\rho,\psi,\phi$ 都有积分 1。函数 $\phi$ 连续，$\phi(0)=0$，且 $\phi'=\psi-\phi$ 几乎处处。定义
$$
 h=\tfrac12(g*\rho)',\qquad H=h*\psi=\tfrac12(g*\phi)',\qquad
 K=-\tfrac14(H*\phi)'=-\tfrac14 H*(\psi-\phi).
$$
$g*\rho$ 在 0 处趋零且局部绝对连续，$h$ 在 0 附近为 $O(t^{-1/2})$。以上导数均可作普通的几乎处处导数。由 $g*g=\mathbf1_{(0,\infty)}$ 得 $2g*H=\phi$。再将该式与自身卷积、求导，得 $4H*H=(\phi*\phi)'$。从 $K$ 的定义也有 $2g*K=-(\phi*\phi)'/4$。故
$$ 2g*H=\phi,\qquad H*H+2g*K=0. \tag{1} $$

## 保证密度非负的数值界

记 $D(u)=e^{-u^2}\int_0^u e^{v^2}\,dv$。换元给 $g*\rho(t)=2D(\sqrt t)/\sqrt\pi$，由 $D'=1-2uD$ 可得
$$
 h(t)=\frac{t^{-1/2}-2D(\sqrt t)}{2\sqrt\pi}
     =\tfrac12(g(t)-(g*\rho)(t)),\qquad t>0 .
$$
先证 $D(u)\le3/5$。对 $0\le u\le5/6$，在积分中使用 $e^{-z}\le1-z+z^2/2$，得
$D(u)\le u-2u^3/3+4u^5/15$。右边递增，在 $5/6$ 处仍小于 $3/5$。此后常数 $3/5$ 满足 $0\ge 1-2u(3/5)$，由微分方程比较即得全域上界。进一步，$D(u)\le1/(2u)+1/6$ 对 $u\le15/13$ 直接来自 $3/5$；对 $u\ge15/13$，右边的导数减去方程右端等于 $u/3-1/(2u^2)\ge0$。另由 $u^2-v^2\ge u(u-v)$ 得 $D(u)\le1/u$。从而
$$
 h(t)\ge-\frac1{6\sqrt\pi},\qquad h(t)\ge-\frac1{2\sqrt{\pi t}},\qquad h(t)\le g(t)/2 .
$$
平滑核 $H$ 保留第一个下界；$t>\delta$ 时还有 $H(t)\ge-1/(2\sqrt{\pi(t-\delta)})$。因 $g$ 递减，$H$ 的上界为 $(2\delta)^{-1}\int_0^\delta g=1/\sqrt{\pi\delta}<10$。于是 $-1<H<10$，$H*\psi$ 和 $H*\phi$ 也在这两个界之间，故 $|K|\le11/4$。

## 单侧约束与质量

取任意 $0<\varepsilon\le10^{-6}$，令 $a=(1-\varepsilon/2)/2$。在 $0<x\le1$ 上定义
$$
 f(x)=g(x)+A H\!\left(\frac{x-a}{\varepsilon}\right)
         +A^2\sqrt\varepsilon\,K\!\left(\frac{x-2a}{\varepsilon}\right),
 \tag{2}
$$
区间外令 $f=0$。当 $x\le0.51$ 时末项为零，前两项之和至少为 $(1/\sqrt{0.51}-A/6)/\sqrt\pi>0$。当 $0.51\le x\le1$ 时，$(x-a)/\varepsilon-\delta>99^2$，所以第一修正项的负部小于 $0.09$，第二修正项的绝对值至多为 $A^2\sqrt\varepsilon\,11/4<0.19$。此处 $g(x)\ge1/\sqrt\pi>1/2$，仍有 $f>0$。

在 $0<s<1$，卷积 (2) 时不会用到 $x>1$ 的函数值。含 $H*K$ 或 $K*K$ 的项从 $3a$ 或 $4a$ 开始，而 $3a>1$。利用 $g(\varepsilon t)=\varepsilon^{-1/2}g(t)$ 和 (1)，其余项给出精确等式
$$
 (f*f)(s)=1+A\sqrt\varepsilon\,\phi\!\left(\frac{s-a}{\varepsilon}\right)\ge1 .
$$

记 $T=(1-2a)/\varepsilon=1/2$ 和 $Y=(1-a)/\varepsilon$。对 (2) 积分后，两修正项的质量之和是
$$
 \int_0^1 f-\frac2{\sqrt\pi}
   =\frac{A\varepsilon}{2}(g*\phi)(Y)
    -\frac{A^2\varepsilon^{3/2}}4(H*\phi)(T). \tag{3}
$$
为估计第二项，由 $h=(g-g*\rho)/2$ 卷积 $\rho$ 并积分可得
$$
 (h*\rho)(t)=\frac{\sqrt t+(1-2t)D(\sqrt t)}{2\sqrt\pi}.
$$
例如将 $g*(\rho*\rho)$ 写为 $\pi^{-1/2}e^{-t}\int_0^t (t-v)e^v v^{-1/2}\,dv$，分部积分即得。由于 $H*\phi=(h*\rho)*\psi*\psi$，在 $T$ 处只平均 $t\in[1/2-2\delta,1/2]$ 的值。此区间 $1-2t\ge0$，故 $(H*\phi)(T)\ge\sqrt{1/2-2\delta}/(2\sqrt\pi)$。

第一项所用的 $Y\ge5\cdot10^5$。在 $g*\phi(Y)$ 的积分中以 $Y/100$ 为界，前段用 $\int\phi=1$，后段用 $\phi(s)\le e^{\delta-s}$，得到
$$
 \sqrt{\pi Y}(g*\phi)(Y)
 \le (0.99)^{-1/2}+2Y e^{\delta-Y/100}<1.01 .
$$
最后一个指数项在所给范围递减；例如用 $e^{Y/100}\ge(Y/100)^4/24$ 即足够。相同的分割也给 $\sqrt{\pi Y}(g*\phi)(Y)\to1$。对固定 $0<\eta<1$ 在 $\eta Y$ 分段，先令 $Y\to\infty$，再令 $\eta\downarrow0$，下界则直接用 $\int_0^Y\phi\to1$。因此 (3) 除以 $\varepsilon^{3/2}$ 的极限是 $A/\sqrt{2\pi}-A^2(H*\phi)(1/2)/4$。

用 $1-a\ge1/2$ 将 (3) 的两项都按 $A\varepsilon^{3/2}/\sqrt{2\pi}$ 衡量，第一项小于 1.01，第二项的绝对值至少为
$$ (A/8)\sqrt{1-4\delta}=(33/32)\sqrt{63/64}>1.02 . $$
于是质量小于 $2/\sqrt\pi-A\varepsilon^{3/2}/(100\sqrt{2\pi})$。取 $\varepsilon=10^{-12}$，严格改进超过 $10^{-20}$；取 $\varepsilon=10^{-6}$，严格改进超过 $10^{-11}$。这给出[单侧卷积模型](power-convolution-fourier-gap.md)的上界，最小可行质量的精确值仍待确定。
