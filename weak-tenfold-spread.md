# 十重位置和的个数与尺度分布

选取[十重能量下界已验证的全部 45 个数字对](weak-sumset-endpoints.md)之一，固定其中一个数字。$A$ 为该数字在 $\sqrt2$ 小数部分的位置集，位置从 1 开始编号。$U(N)$ 计数前 $N$ 位落在所选数字对之外的位置。记

$$u(m)=\#\{i,j\in A:i<j,\ i+j=m\},\qquad E(N)=\#\{m\le N:u(m)\ge10\}.$$

令 $J(N)$ 为含有至少一个 $m\le N$、$u(m)\ge10$ 的二进尺度 $(2^{j-1},2^j]$ 的数目。对任意 $N\ge1$ 有

$$\log\!\left(2+\frac{N}{1+U(N)^2}\right)
\ll (J(N)+1)\log\!\left(2+\frac{E(N)}{J(N)+1}\right)\ll 1+E(N). \tag{1}$$

常数可以在 45 对及两种颜色上统一。特别地，如果某列前缀满足 $U(N)\le N^{1/2-\delta}$，则该列上的两种颜色各有 $\gg_\delta\log N$ 个不同的十重中心。若尾部只使用这两个数字，结论对每个充分大的前缀成立。若在这些前缀中某颜色还满足 $E(N)\le C\log N$，则该颜色在 $\gg_{C,\delta}\log N$ 个不同的二进尺度中都出现十重中心。

## 从每个前缀的能量累积到不同中心

写 $T(t)=\sum_{m\le t:\,u(m)\ge10}u(m)^2$，$A(t)=|A\cap[1,t]|$。[平方和下界](weak-tenfold-energy.md)给出绝对常数 $c_0,c_1>0$ 和 $N_0$，使得整数 $t\ge N_0$ 且 $U(t)\le c_0\sqrt t$ 时有 $T(t)\ge c_1t$。

对整数 $m\le N/2$，把 $A\cap[1,m]$ 的全部两两配对按和分组。低重中心每个至多容纳 9 对，最多有 $2m$ 个。每个高重中心的各对端点不交，故从这个截集中至多得到 $A(m)/2$ 对。因此

$$A(m)(A(m)-1)\le36m+E(N)A(m),\qquad
2u(m)\le A(m)\le E(N)+1+6\sqrt m. \tag{2}$$

令 $Y$ 是不小于 $\max(1,N_0,(U(N)/c_0)^2,(E(N)+1)^2)$ 的最小 2 的幂。因此 $Y\ll(1+U(N)^2)(1+E(N))^2$。在 $Y\le t\le N/2$ 上，$U(\lfloor t\rfloor)\le U(N)\le c_0\sqrt Y$，故 $T(t)\gg t$。根据 (2)，$u(m)^2\ll\max(Y,m)$ 对 $m\le N/2$ 成立。若 $Y<N/2$，交换有限和与积分得到

$$\log\frac{N}{2Y}\ll\int_Y^{N/2}\frac{T(t)}{t^2}\,dt
\le\sum_{m\le N/2:\,u(m)\ge10}\frac{u(m)^2}{\max(Y,m)}\ll E(N).$$

若 $Y\ge N/2$，取左端为零。加上 $O(1+\log(1+E(N)))$ 即得 (1) 中从外位数到总中心数的直接界。这也解释了单个中心为何不能在任意多个倍增尺度上反复提供同样的归一化能量。

## 二进尺度的占用数

把 $m\le Y$ 的十重中心数记为 $e_0$，对 $j\ge1$ 令 $e_j$ 是 $(2^{j-1}Y,2^jY]$ 中的十重中心数，只计至 $N/2$。当 $2^kY\le N/2$、$k\ge0$ 时，(2) 及能量下界给出统一的 $c>0$，使

$$c\le\sum_{j=0}^k e_j2^{-(k-j)}.$$

写 $2^{-h}=(3/4)^h(2/3)^h$，因 $\sum_{h\ge0}(3/4)^h=4$，必有 $0\le j\le k$ 满足 $e_j(2/3)^{k-j}\ge c/8$。固定一个这样的 $j$，它能覆盖的 $k$ 数目至多是 $O(1+\log(1+e_j))$。有正计数的 $j$ 至多 $J(N)+1$ 个；$j=0$ 合并了所有较早尺度。对凹函数 $x\mapsto\log(2+x)$ 应用 Jensen 不等式，补上零计数至 $J(N)+1$ 项，可得

$$\max\!\left(0,\log\frac N{2Y}\right)\ll (J(N)+1)\log\!\left(2+\frac{E(N)}{J(N)+1}\right).$$

由 $(1+E/k)^k\ge1+E$（$k=J+1$）可将 $O(1+\log(1+E))$ 也吸收到右侧，得到 (1) 的首个不等式。末个不等式由 $J\le E$ 及 $\log(2+x)\le1+x$ 得到。如果 $E\le C\log N$ 且 $U\le N^{1/2-\delta}$，用 $x\log(2+C/x)\to0$（$x\downarrow0$）得到开头的尺度占比结论。

若 $U(N)=O(1)$，即使 $E(N)$ 大于对数阶，也能无条件得到 $J(N)\ge(\log\log N)/\log 3-O(1)$，其中有界项可依赖于尾部起点。事实上，大 $t$ 均有 $T(t)\ge c_1t$，而 $T(2^a)\le 2^{3a}$ 来自 $u(m)\le m$。两相邻占用尺度的指数 $a<b$ 满足 $T(2^{b-1})=T(2^a)$，因而 $b\le3a+O(1)$。所有充分大的前缀都有线性能量，所以占用尺度无穷多个，迭代该不等式即可覆盖任意给定的末端尺度。

仅保留 $T(N)\gg N$ 和 (2) 对权重的上界时，上述对数阶有具体边界。抽象权重 $v(2^j)=\lfloor2^{j/2}\rfloor$，其余 $v=0$，则平方和为 $\asymp N$、达到十的权重只有 $\asymp\log N$ 个、一阶和为 $\asymp\sqrt N$。这个例子没有被实现为某个位置集的表示函数。由此得到的仍是一个关于如何使用卷积约束的问题。

## 若十重一阶质量仍为次线性，少数颜色在同余类上必须怎样分布

这部分取数字对 $\{1,4\}$，令 $S(N)=\sum_{m\le N:\,u(m)\ge10}u(m)$。假设对整个序列有 $U(N)=o(\sqrt N)$ 且所选颜色满足 $S(N)=o(N)$。对每个固定的 $k\ge1$、$(k,81)=1$ 和每个模 $k$ 剩余类 $l$，有

$$\#\{a\in A:a\le N,\ a\equiv l\pmod k\}
\sim\frac1k\sqrt{\frac{8\mu}{\pi}}\sqrt N,
\qquad \mu=\frac{360+c}{81}.$$

若 $A$ 对应 4 则 $c=4$，对应 1 则 $c=1$。该假设允许个别表示数任意大。

首先 $\binom{A(N)}2\le18N+S(2N)$，故 $A(N)\ll\sqrt N$。设 $d_n$ 是 $z=\sum_m u(m)10^{-m}$ 的常规十进位数位。[周期直方图及带外位的误差](weak-binary-sumset.md)给出 $\sum_{n\le N}d_n=\mu N+o(N)$。[滑动周期窗口](weak-tenfold-fourier.md)给出 $\#\{n\le N:d_n\ne d_{n+81}\}=o(N)$，且除 $o(N)$ 个起点外，每个向前长 81 的窗口均有一个 9。

记 $b_n=\lfloor\sum_{h\ge1}u(n+h)10^{-h}\rfloor$。数位恒等式为 $u(n)+b_n=d_n+10b_{n-1}$。因 $(b_n-1)_+\le\sum_{h\ge1}(u(n+h)-9)_+10^{-h}$，对 $n\le N+81$ 求和，$n+h\le2N$ 的贡献为 $O(S(2N))$，其余部分因 $u(m)\le m$ 是 $O(N^2 10^{81-N})$，故 $\sum_{n\le N+81}(b_n-1)_+=o(N)$。除去 $o(N)$ 个起点，随后 81 步的 $u$ 均不超过 9、$b$ 均不超过 1，且有某个 $d$ 非零。若起点的进位为正，则数位恒等式迫使下一数位为零且下一进位为 1，逐步传播至该非零位即矛盾。于是 $\sum_{n\le N}b_n=o(N)$，并有

$$\sum_{n\le N}|u(n)-d_n|=o(N),\qquad
\sum_{n\le N}u(n)=\mu N+o(N),\qquad
\sum_{n\le N}|u(n)-u(n-81)|=o(N),$$

约定非正下标处 $u=0$。令 $F(z)=\sum_{a\in A}z^a$、$V(z)=\sum_{n\ge1}u(n)z^n$。当 $r\uparrow1$，Abel 求和给出 $V(r)\sim\mu/(1-r)$ 且 $F(r^2)\ll(1-r)^{-1/2}$。由 $F(z)^2=2V(z)+F(z^2)$ 得到 $F(r)\sim\sqrt{2\mu}(1-r)^{-1/2}$。对任一非平凡 $k$ 次单位根 $\zeta$，因为 $\zeta^{81}\ne1$，上面的 81 步差分估计给出

$$|(1-(r\zeta)^{81})V(r\zeta)|\le\sum_n |u(n)-u(n-81)|r^n=o((1-r)^{-1}),$$

即 $F(r\zeta)=o((1-r)^{-1/2})$。用单位根正交性投影到一类 $l$，得到 $\sum_{a\equiv l\,(k)} r^a\sim k^{-1}\sqrt{2\mu}(1-r)^{-1/2}$。该级数系数非负，由 Hardy–Littlewood–Karamata 定理及 $\Gamma(3/2)=\sqrt\pi/2$ 得到声称的计数渐近。[Hardy–Littlewood 的非负系数幂级数定理](https://doi.org/10.1112/plms/s2-13.1.174)

同一衰减估计还给出无理旋转的等分。对每个无理数 $\theta$ 和每个正长度的模 1 区间 $I$，仍在 $S(N)=o(N)$、$U(N)=o(\sqrt N)$ 的假设下，有

$$\#\{a\in A:a\le N,\ \{a\theta\}\in I\}\sim |I|\sqrt{8\mu/\pi}\,\sqrt N.$$

事实上，前述估计适用于每个满足 $\zeta^{81}\ne1$ 的单位复数。对 $h\in\mathbb Z\setminus\{0\}$ 取 $\zeta=e^{2\pi i h\theta}$，得到 $F(r\zeta)/F(r)\to0$。概率测度 $F(r)^{-1}\sum_{a\in A}r^a\delta_{\{a\theta\}}$ 的所有非零 Fourier 系数因此趋零；以三角多项式一致逼近连续函数，得到这些测度弱收敛至圆周上的均匀测度。区间边界为零测集，所以只保留 $\{a\theta\}\in I$ 的非负子级数与 $|I|F(r)$ 渐近相等。再用同一个非负系数 Tauber 定理即得结论。若 $1,\theta_1,\ldots,\theta_s$ 在 $\mathbb Q$ 上线性独立，在同一证明中用 $e^{2\pi i\boldsymbol h\cdot\boldsymbol\theta}$，便得到相应的多维长方体体积比例。

另一颜色 $B$ 在这些中心的重数也可以定位。所有以 $m$ 为和的严格正整数对共有 $\lfloor(m-1)/2\rfloor$ 个，端点两两不交。至多 $A(m)+U(m)=O(\sqrt m)$ 对含有 $B$ 之外的端点，故 $u_B(m)=m/2+O(\sqrt m)$ 对每个 $m$ 都成立。于是该假设下，由 (1) 得到的每个充分大的 $A$ 色十重中心也同时是 $B$ 色十重中心。

[Lean 模块](Formal/DecimalBlocks/WeakTenfoldSpread.lean)检验 (2) 的二次不等式、每个中心的归一化能量上界求和，以及二进尺度的几何核覆盖引理。积分换序、Jensen 不等式的应用和条件性的 Tauber 渐近由上文证明。
