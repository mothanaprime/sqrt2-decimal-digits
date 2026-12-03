# 平方根数位的频率偏差能把上极限提高多少？

取正非平方整数 $m$、偶数进制 $b\ge2$，令 $P=\lfloor\sqrt m\rfloor$，$e_n$ 为其第 $n$ 个小数位，$S(N)=\sum_{n=1}^N e_n$，$L=\limsup S(N)/\sqrt N$。写 $F(z)=\sum_{n\ge1}e_nz^n$ 和 $e(t)=\exp(2\pi i t)$。对任何 $r\uparrow1$ 及频率 $\theta_r$ 满足 $\|\theta_r\|/(1-r)\to\infty$，有
$$
 L^2\ge\frac{8(b-1)}{\pi}
+\frac{4(b-1)}\pi\limsup_{r\uparrow1}
 \frac{(1-r)|F(r e(\theta_r))|^2}{|b e(\theta_r)-1|}. \tag{1}
$$
特别地，若在任一固定非整数频率上存在平方根量级的加权偏差，主系数便严格超过 $8(b-1)/\pi$。在真实二进制 $\sqrt2$ 上，$8/\pi$ 是 Dubickas 证明的上极限下界。[Dubickas，定理 3](https://doiserbia.nb.rs/img/doi/1452-8630/2019/1452-86301900014D.pdf#page=3)

**整数进位给出的整圆估计。** 令 $c_s=[z^s](P+F(z))^2$，$T_n=\sum_{k>n}c_k b^{n-k}$ 为正整数进位，其生成函数记为 $T(z)$。将 $bT_{n-1}=c_n+T_n$ 求和，得
$$ (P+F(z))^2=m+(bz-1)T(z). $$
设 $D(z)=T(z)-2/(1-z)$。进位 $T_n=1$ 时，除 $n=0$ 外必有 $n=2i$ 且 $e_i$ 为奇数，因为有序数对只有对角项能贡献奇数。因此
$$ |D(r e(\theta))|\le D(r)+2(1+F(r^2)),\qquad
 T(r)=\frac{(P+F(r))^2-m}{br-1}. $$
只需考虑 $L<\infty$。分部求和给 $\limsup_{r\uparrow1}\sqrt{1-r}\,F(r)\le\Gamma(3/2)L$，这是对上界 $S(n)\le(L+\epsilon)\sqrt n$ 的加权积分，有限初段的贡献趋零。因此
$$ \limsup (1-r)|D(r e(\theta))|\le\frac{\pi L^2}{4(b-1)}-2 $$
对所有频率一致。回代平方恒等式时，$2/(1-re(\theta_r))$ 项在乘上 $1-r$ 后趋零，$\lvert b e(\theta_r)-1\rvert\ge b-1$。由于 $F(r)=O((1-r)^{-1/2})$，也可在平方中把 $P+F$ 换成 $F$。两边除以 $|b e(\theta_r)-1|$ 并取上极限即得 (1)。[偶进制进位的构造](binary-sqrt2-fourier-liminf.md)

**达到或接近上极限下界。** 记 $c_b=\sqrt{8(b-1)/\pi}$。若 $L\le c_b(1+\delta)$、$0<\delta<1/2$，则
$$
 \limsup_{N\to\infty}\frac1{\sqrt N}
 \sup_{\theta\in\mathbb R}\left|\sum_{n=1}^N
 \left(e_n-\sqrt{\frac{2(b-1)}{\pi n}}\right)e(n\theta)\right|
 \ll_{b,m}\sqrt\delta\log(2/\delta). \tag{2}
$$
当 $L=c_b$ 时左端为零。因此对任意固定模数 $q$，每个位置余类都分得渐近 $S(N)/q$ 的数位和；对每个固定无理 $\beta$，按数位值加权的 $\{\beta n\}$ 等分布。在二进制这就计 1 出现的位置。任取 $N\|\theta_N\|\to\infty$ 的频率，有 $\sum_{n\le N}e_n e(n\theta_N)=o(\sqrt N)$，因为分部求和给 $\lvert\sum_{n\le N} n^{-1/2}e(n\theta)\rvert\ll\|\theta\|^{-1/2}$。

为证 (2)，取 $r=e^{-1/N}$、$Q(z)=\sqrt{2(b-1)/(1-z)}$ 为正实支的解析延拓。上面给出整圆上一致的平方误差
$$ \sup_{|z|=r}|(P+F(z))^2-Q(z)^2|\le E_N,\quad E_N=O_{b,m}(\delta N)+o(N), $$
因为两个平方之差恰为 $m-2b+(bz-1)D(z)$。在 $|Q|^2>2E_N$ 的弧上，$(P+F)/Q$ 的平方离 1 小于 $1/2$。该弧若非空则连通且包含正实点，故商的实部为正；于是 $|P+F-Q|\le E_N/|Q|$。其余弧上直接用两个函数各为 $O(\sqrt{E_N})$，得整圆函数误差 $O(\sqrt{E_N})$。

最后选一个紧支函数 $\psi_h$，在 $[0,1]$ 上等于 $e^x$，在负半轴上用固定光滑函数截断，在 $[1,1+h]$ 衰减到零。可取 $\|\psi_h\|_1+\|\psi'_h\|_1=O(1)$，且一阶导数的总变差为 $O(1/h)$。两次分部积分给 $\int|\widehat\psi_h|\ll\log(2/h)$，因为 Fourier 变换被常数倍的 $\min(1,1/|u|,1/(hu^2))$ 控制。通过 Fourier 反演把整圆函数误差转成权重为 $r^n\psi_h(n/N)$ 的系数误差。该权重在 $0\le n\le N$ 恰为 1。用[两次卷积的近等号稳定性](critical-digit-profile-stability.md)控制右端宽 $hN$ 的真实数位和，得到其上极限除以 $\sqrt N$ 为 $O_{b,m}(h+\delta^{2/3})$。该稳定性对 $\sqrt m$ 在偶进制适用，因为真实平方的临界卷积支配可取 $\kappa=2(b-1)$；不必改变 $\sqrt m$ 的整数部分。$Q$ 的第 $n$ 个系数是 $\sqrt{2(b-1)}\binom{2n}{n}4^{-n}$，与 (2) 中的参照相差 $O_b(n^{-3/2})$。取 $h=\sqrt\delta$ 得 (2)，令 $\delta\downarrow0$ 得等号情形。

在二进制还可从 $D(r)$ 的估计直接读出：若 $L=c_2$，则 $\sum_{n\le N}|T_n-2|=o(N)$（在 $r=e^{-1/N}$ 的绝对值加权和里，每个已读位置权重至少 $e^{-1}$）。于是递推给 $\sum_{n\le N}|c_n-2|=o(N)$。这允许少数和值具有很高表示数，实际强迫出来的重复表示及其对上极限的正次项另见专题。[有限进位求和的 Lean 引理](Formal/DecimalBlocks/CriticalBinarySpectrum.lean)
