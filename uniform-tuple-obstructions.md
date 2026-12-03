# 任意 $d+1$ 个向量移位的同时逼近

设 $d\ge1$，固定任意 $\theta_1,\ldots,\theta_{d+1}\in\mathbb R^d$。存在只依赖 $d$ 的常数 $C_d$，使对每个充分大的 $T$，可选择同一个 $\xi\in\mathbb R^d$ 及非零整向量 $u_1,\ldots,u_{d+1}$，满足
$$
 |u_i|_\infty\le T,\qquad
 u_i\cdot(\xi-\theta_i)\in\mathbb Z\ (1\le i\le d),\qquad
 \|u_{d+1}\cdot(\xi-\theta_{d+1})\|\le C_dT^{-2d}.
$$
这里 $\|\cdot\|$ 表示到最近整数的距离，且构造中最后一行也可与前 $d$ 行逐一不同。

**构造。** 取大素数 $p$，令 $b=\lfloor p^{1/d}\rfloor$ 及 $a=(1,b,\ldots,b^{d-1})$。先取行 $u_j=b e_j-e_{j+1}$（$1\le j<d$）。再用带有 $d$ 项的 $b$ 进制展开 $p=\sum_{j=0}^{d-1} c_j b^j$，其中前 $d-1$ 项系数属于 $[0,b-1]$，$c_{d-1}=\lfloor p/b^{d-1}\rfloor\in[b,2^d b]$。置 $u_d=(c_0,\ldots,c_{d-1})$。前 $d-1$ 行张成 $a^\perp$，最后一行与 $a$ 内积为 $p$，故这些行独立，且模 $p$ 都与 $a$ 正交。解实线性方程 $u_i\cdot\xi_0=u_i\cdot\theta_i$（$1\le i\le d$）。无论取哪个整数 $k$，把 $\xi_0$ 移至 $\xi_0+ka/p$ 都保持前 $d$ 个误差为零。

令 $B=\lfloor b/4\rfloor$，$w=p(\xi_0-\theta_{d+1})$。对 $\{0,\ldots,B\}^d$ 中各 $v$ 考虑圆周上的 $v\cdot w\bmod1$。两个最近邻点（或一对重合点）给出非零差向量 $u$，其大小至多 $B$，且有整数 $n$ 使
$$
               |u\cdot w-n|\le (B+1)^{-d}.
$$
整数 $u\cdot a$ 非零，因为首个非零 $b$ 进制系数 $u_j$ 的绝对值严格小于 $b$，其余更高项被多一个 $b$ 整除。又有 $|u\cdot a|\le B(b^d-1)/(b-1)<p$。故可取 $k\bmod p$ 使 $n+k(u\cdot a)\equiv0\pmod p$。置 $\xi=\xi_0+ka/p$，最后一个误差就至多 $(B+1)^{-d}/p\ll_d p^{-2}$。由于 $u$ 的大小至多 $b/4$，前 $d$ 行的大小均至少为 $b$，可取 $u_{d+1}=u$。

给定充分大的 $T$，用 Bertrand 定理选 $p\asymp_d T^d$，且 $p\le (T/2^d)^d$，便使全部行大小至多 $T$。这给出声称的逐尺度结论。

**与显式代数元组的比较。** 对 $s=d+1$，[整数矩下界](uniform-diophantine-tuples.md) 给 $E\gg T^{-d(d+2)}$，以上构造给 $E\ll T^{-2d}$。两端之间的指数仍有差距。一维二次元组另有 [Pell 分母构造](prime-stride-sharpness.md) 使临界幂指数匹配。这里的构造适用于任意移位，仅给出上界，文献优先权尚待核对。

## 纯根式的 $d+1$ 个移位可再提高一幂

令 $n=d+1$，$\lambda=2^{1/n}$，$\alpha=(\lambda,\ldots,\lambda^d)$。给定互异整数 $t_0,\ldots,t_d$，对每个充分大的 $T$，存在一个 $\xi$ 与两两不同的非零整数向量 $u_i$，各 $|u_i|_\infty\le T$，满足
$$
           \max_{0\le i\le d}\|u_i\cdot(\xi-t_i\alpha)\|
                      \ll_{d,t} T^{-(2d+1)} .
$$

取 $K=\mathbb Q(\lambda)$，各嵌入记作 $\sigma_k(\lambda)=\zeta^k\lambda$，其中 $\zeta=e^{2\pi i/n}$、$0\le k<n$，并把 $\sigma_0$ 作为实嵌入。取一个大参数 $V$。对整盒 $[0,\lfloor V\rfloor]^d$ 中的点应用上文的圆周抽屉论证，得到
$$
 \epsilon=a_0+a_1\lambda+\cdots+a_d\lambda^d,\qquad
 (a_1,\ldots,a_d)\ne0,\qquad
 |a_j|\ll_d V,\quad 0<|\epsilon|\ll_d V^{-d}.
$$
这里使用 $X^n-2$ 不可约，因而 $\epsilon$ 非零。所有非恒等嵌入满足 $|\sigma_k(\epsilon)|\ll_d V$。另一方面整数 $|N_{K/\mathbb Q}(\epsilon)|\ge1$，将第 $k$ 个因子单独留下，用其余各因子的上界，得到每个 $k\ne0$ 均有 $|\sigma_k(\epsilon)|\gg_d V$。

令 $\bar t=n^{-1}\sum_i t_i$，$\tau_i=t_i-\bar t$。有限傅里叶展开给
$$
 \tau_i=\sum_{k=1}^{n-1}\beta_k\zeta^{ki},\qquad
 \beta_k=\frac1n\sum_{j=0}^{n-1}\tau_j\zeta^{-kj}.
$$
常数频率为零。取 $c_i=\lambda^i$ 及 $z_i=c_i\epsilon$，从而 $\tau_i c_i=\sum_{k\ne0}\beta_k\sigma_k(c_i)$。定义
$$
 b_k=\frac{\beta_k\epsilon}{\sigma_k(\epsilon)}\quad(k\ne0),
 \qquad b_0=-\sum_{k\ne0}b_k,\qquad
 L(z)=\sum_{k=0}^{n-1} b_k\sigma_k(z).
$$
这是 $K$ 上取实值的 $\mathbb Q$ 线性泛函，因共轭指标系数成对共轭。它满足 $L(1)=0$、$|b_0|\ll_{d,t} V^{-(d+1)}$，并且对每个 $i$ 有
$$
                    L(z_i)=\tau_i z_i+b_0 z_i .
$$

写 $z_i=\sum_{j=0}^d A_{ij}\lambda^j$。由 $\lambda^n=2$，各 $A_{ij}$ 均为大小 $O_d(V)$ 的整数。令
$$
 u_i=n(A_{i1},\ldots,A_{id}),\qquad
 p_i=n\tau_i A_{i0}\in\mathbb Z,\qquad
 \xi=(L(\lambda),\ldots,L(\lambda^d))+\bar t\alpha .
$$
由于 $L(1)=0$，
$$
          p_i-u_i\cdot(\xi-t_i\alpha)
             = n\big(\tau_i z_i-L(z_i)\big)
             =-n b_0 z_i\ll_{d,t} V^{-(2d+1)}
$$
（末式指绝对值界）。若某 $u_i=0$，则 $c_i\epsilon$ 为有理数；若 $u_i=u_j$、$i\ne j$，则 $(c_i-c_j)\epsilon$ 为有理数。对应的固定因子 $c_i$ 或 $c_i-c_j$ 在每个嵌入下均非零。其与 $\epsilon$ 的乘积在恒等嵌入下趋于零，而在其余嵌入下绝对值均趋于无穷，不能是有理数。取 $V$ 为 $T$ 的充分小固定倍数即得结论。

所以这些指定元组在 $s=d+1$ 的临界指数位于 $[2d+1,d(d+2)]$。$d=1$ 时两个端点同为 $3$；$d=2$ 时区间为 $[5,8]$。这里没有确定 $d>1$ 的确切指数。

构造还指定了移动点附近的空间尺度。令 $\xi_*=\bar t\alpha$ 为各移位的重心。所有 $b_k=O_{d,t}(V^{-(d+1)})$，所以 $|\xi-\xi_*|_\infty\ll_{d,t}T^{-(d+1)}$。反过来，取一个 $t_i\ne\bar t$，写 $\bar t-t_i=a/b$，其中 $a\ne0$、$b>0$。对所有 $0<|u|_\infty\le T$，域范数下界给
$$
 \|u\cdot(\xi_*-t_i\alpha)\|
       \ge b^{-1}\|(au)\cdot\alpha\|\gg_{d,t} T^{-d}.
$$
将移动点改为 $\xi$，这一距离至多改变 $dT|\xi-\xi_*|_\infty$。故任何实现所有误差 $o(T^{-d})$ 的移动点，其距重心都至少为常数倍 $T^{-(d+1)}$。上述傅里叶构造在每一大尺度都能以这个量级的位移实现 $O(T^{-(2d+1)})$ 的误差。

这一步傅里叶消去有一条精确的维数限制。若想用同一组固定系数和更多固定的 $c_i\in K^\times$ 实现 $\tau_i c_i=\sum_{k\ne0}\beta_k\sigma_k(c_i)$，右侧定义一个 $\mathbb Q$ 线性映射。它在所有 $c_i$ 的有理张成空间上取值于同一空间，且 $c_i$ 是属于互异有理特征值 $\tau_i$ 的特征向量。这些特征向量线性无关，因此最多只能有 $[K:\mathbb Q]=d+1$ 个。此限制只涉及这里的共同 $\epsilon$ 和固定系数消去法。

Lean 已验证零均值列表的有限傅里叶展开、共轭系数消去的恒等式及固定嵌入关系的维数限制。逐尺度代数整数的选择、范数估计和移动点的位置以本文的书面证明为据。[Lean 模块](Formal/DecimalBlocks/AlgebraicTupleObstruction.lean)
