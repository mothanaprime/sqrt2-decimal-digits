# 有理 S-单位位移下同时逼近多个代数数的分母

固定有限素数集 $S$ 以及实代数数 $\alpha_1,\ldots,\alpha_m$，要求 $m\ge1$，$1,\alpha_1,\ldots,\alpha_m$ 在 $\mathbb Q$ 上线性无关。以下 $\log$ 指十进对数。令 $N=10^k$，$z=u/d\ge1$ 为正有理 $S$-单位，写成互素正整数之比，且 $u,d\le10^N$。给定 $0<L\le N$，定义

$$
 B_z(L)=\min\{b\ge1:\ b\in\mathbb Z,\ \exists\boldsymbol a\in\mathbb Z^m,
              \ \max_j|z\alpha_j-a_j/b|\le10^{-L}\}.
$$

**命题。** 对每个 $\epsilon>0$，在自然密度一的尺度 $k$ 上，逐一取遍上述 $z,L$ 后仍有

$$
  |(m+1)\log B_z(L)-mL|
  \ll_{\boldsymbol\alpha,S,\epsilon}N\frac{(\log(2k))^{1+\epsilon}}{\sqrt{k}}. \tag{1}
$$

这里用 Stephan 2026 年 11 月预印本的多权区间定理。若仅使用已发表的 Evertse–Ferretti 固定权定理，在另一密度一尺度集上，右边可取 $O_{\boldsymbol\alpha,S,\epsilon}(N k^{-1/(s+2)}(\log(2k))^{2/(s+2)+\epsilon})$，其中 $s=|S|$。[Stephan 定理 2.1](https://arxiv.org/abs/2611.16536) · [Evertse–Ferretti 定理 2.3 及命题 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf) · [一维十进位移的加法精度界](prime-window-additive-precision.md)

**下界。** 令 $K\le k<2K$、$1/K\le y\le1$、$A=yN$。考虑某个见证 $\boldsymbol a/b$ 有 $mL-(m+1)g\ge A$，其中 $g=\log b$。记 $W=L+\log u+\log d$，则 $A/m\le W\le3N$。对整数向量 $(a_1d,\ldots,a_md,bu)$，在包含全部 $\alpha_j$ 的固定正规闭包中选取下表的形式。每个无穷位都选其系数的共轭，使该处嵌入同时给出指定的全部 $\alpha_j$。下表每项是绝对值的对数上界，在每个数域位 $w$ 乘上相对局部次数 $d_w$。记 $U_p=v_p(u)\log p$、$D_p=v_p(d)\log p$。

| 位 | 前 $m$ 个形式及各自上界 | 最后一个形式及上界 |
|---|---|---|
| $\infty$ | $X_j-\alpha_{j,w}Y$, $g+\log d-L$ | $Y$, $g+\log u$ |
| $p\in S$ | $X_j$, $-D_p$ | $Y$, $-U_p$ |

其余有限位用坐标形式和零权。局部行列式都是 1。令 $M=2(s+1)$、$T=10^{MW}$。若某一行的 $m+1$ 个指数为 $e_j$，均值为 $\bar e$，则取局部权 $d_w(e_j-\bar e)/(MW)$。各行指数的极差至多 $W$，故全族权共享每个活动位的非负上界 $d_w/M$，这些上界总和为 $(s+1)/M\le1$。参数 $R$ 固定取得足够大，以罩住形式数与权的有限支撑。因为 $\sum_p U_p=\log u$、$\sum_p D_p=\log d$，局部均值相加给

$$
 \log H_{\mathcal L,\mathbf c,T}(\boldsymbol x)
 \le \frac{(m+1)g-mL}{m+1}\le -\frac A{m+1}.
$$

取 $\delta=y/(3M(m+1))$ 即有 $H_{\mathcal L,\mathbf c,T}(\boldsymbol x)\le T^{-\delta}$。Stephan 定理 2.1 对全部权同时给 $O(y^{-2}\log(2/y))$ 个区间 $[T_j,T_j^\omega]$，其中 $\omega\ll 1/y$。初始区间的对数高度上界为 $O(1+y^{-1})$，而 $\log T\ge MA/m$，对充分大的 $K$ 已超过门槛。所有可能的例外真子空间属于只依赖固定形式及固定数域的有限集合。每个空间中的有理向量张成一个有理真子空间，故服从某条固定非零有理线性关系。归一化后的坐标 $a_jd/(bu)$ 距 $\alpha_j$ 至多 $10^{-L}/z\le10^{-L}$。因 $L\ge A/m\to\infty$，若这样的关系反复出现，将违背 $1,\alpha_1,\ldots,\alpha_m$ 的线性无关性。

同一区间中 $W$ 的最大最小比至多 $\omega$。由 $y10^k/m\le W\le3\cdot10^k$，区间中尺度的最大最小比 $10^{k_2-k_1}\le 3m\omega/y$。因此有下界见证的尺度数为 $O(y^{-2}\log^2(2/y))$。固定权版本中，记 $x_p=(U_p-D_p)/W$。每个有限位的指数差除以 $W$ 后等于 $-x_p$（末项减前项）。实位的相应差等于 $1-\sum_p|x_p|+\sum_p x_p$，这里用了 $(u,d)=1$。中心化后各权是这 $s$ 个坐标的 Lipschitz 函数。在 $[-1,1]^s$ 的网格中，每个非空小格取一个实际权组作代表。取网格边长 $c_{m,S}y$ 且 $c_{m,S}$ 足够小，所有位上取最大值造成的总对数损失至多 $A/(2(m+1))$。固定权区间定理逐格应用，故有见证的尺度数为 $O(y^{-(s+2)}\log^2(2/y))$。

**上界。** 在没有上述下界见证的尺度，取 $H=\lceil10^{(L+A)/(m+1)}\rceil$、$h=\log H$。同时 Dirichlet 逼近给 $1\le b\le H^m$、$\boldsymbol a\in\mathbb Z^m$ 使 $\max_j|z\alpha_j-a_j/b|\le1/(bH)$，可由 $H^m+1$ 个点落在 $H^m$ 个小立方体直接得到。若 $B_z(L)>H^m$，则 $l=\log b$ 满足 $L'=l+h<L$，且 $l<L-h\le mh-A$。于是此分数在 $0<L'<L\le N$ 达标，却有 $(m+1)l<mL'-A$，矛盾。故 $(m+1)\log B_z(L)\le mL+mA+O_m(1)$。分别在两项例外数估计中取 $y=K^{-1/2}(\log(2K))^{1+\epsilon}$ 和 $y=K^{-1/(s+2)}(\log(2K))^{2/(s+2)+\epsilon}$，例外数均为 $o(K)$。合并二进区间即得两项密度一结论。

**每个坐标可选不同位移。** (1) 也同时适用于 $(z_1\alpha_1,\ldots,z_m\alpha_m)$，其中每个 $z_j=u_j/d_j\ge1$ 独立满足上述高度和素数支撑条件。用有理向量 $(a_1/z_1,\ldots,a_m/z_m,b)$，并取 $W=L+\sum_j(\log u_j+\log d_j)\le(2m+1)N$。实位前 $m$ 个指数变为 $g-L-\log z_j$，有限位对应指数为 $v_p(z_j)\log p$。末项分别为 $g$、0。各 $j$ 的位移对数逐个抵消，所得总均值相同。每行极差仍至多 $W$，故共同上界、例外子空间排除、区间计数及 Dirichlet 论证均适用。若需整数向量，可同乘 $\mathrm{lcm}(u_1,\ldots,u_m)$，乘积公式使扭曲高度不变。

[权在各素位抵消及共同分母深度反推的 Lean 引理](Formal/DecimalBlocks/PrimeWindowIntervalScales.lean)验证了两项有限代数步骤。所用区间定理及高维 Dirichlet 的应用见上面的证明。
