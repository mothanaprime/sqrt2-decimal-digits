# 只写 0 和 9 时，变位能否集中在偶数位置？

若 $\sqrt2$ 的一个固定十进制尾部只写 0 和 9，那么下面的二择一适用于每个充分长的前缀。或者前 $N$ 位已有正幂量级的变位，或者在末段 $[\lceil N/100\rceil,N)$ 中，奇数位置和偶数位置各至少发生一次变位。这里的变位位置 $j$ 指第 $j$ 位与第 $j+1$ 位不同，位置自小数起点向后编号。证明只用前 $N$ 位属于 $\{0,9\}$，因此也适用于单个满足此条件的有限前缀。

具体地，固定 $L\ge0$，置 $X=10^L\sqrt2$，$H=\lfloor X\rfloor$。将 $X$ 的前 $N$ 个小数位写成 $9s_0,\ldots,9s_{N-1}$，其中 $s_j\in\{0,1\}$。令
$$ R(N)=1+\#\{1\le j<N:s_j\ne s_{j-1}\},\qquad I_N=[\lceil N/100\rceil,N)\cap\mathbb Z.$$
存在绝对的 $\eta>0$ 及只依赖 $L$ 的 $c_L>0$，使得
$$
\boxed{\quad I_N\text{ 中若缺少任一种奇偶性的变位，则 } R(N)\ge c_L N^\eta.\quad} \tag{1}
$$
环带内完全没有变位时也满足前提。[端点数位的基础截断与三种余数情形](endpoint-frobenius-phases.md)

## 模 3 和模 11 读出两个状态

取 $u_0=H+s_0$，$u_i=s_i-s_{i-1}$（$1\le i<N$），令 $Y(T)=\sum_{i=0}^{N-1}u_iT^i$。相邻差的望远镜求和给 $|Y(1/10)-X|\le 10^{1-N}$，且 $\sum_i|u_i|\ll_L R(N)$。对 $p=3,11$ 取整数多项式
$$ P_p=Y^p-(2\cdot10^{2L})^{(p-1)/2}Y.$$
其在 $1/10$ 的绝对值为 $O_L(10^{-N})$，系数绝对值总和为 $O_L(R(N)^p)$。对每个 $0\le j<N$ 形成整数截断 $S_j=\sum_{a\le j}[T^a]P_p\,10^{j-a}$。由 $S_j=10^jP_p(1/10)-\sum_{a>j}[T^a]P_p\,10^{j-a}$，对 $j$ 作几何求和，非零截断至多 $O_L(R(N)^p)$ 个。

设 $V_p(j)=\sum_{i\le j}u_i10^{-i}\pmod p$，逆元取在 $\mathbb F_p$ 中。模 $p$ 将 $Y^p$ 化为 $Y(T^p)$，再用 $10^p\equiv10\pmod p$。由于 $2^{(p-1)/2}\equiv-1\pmod p$ 对 $p=3,11$ 都成立，得到
$$ V_p(j)=-V_p(\lfloor j/p\rfloor) \tag{2}$$
至多在 $E_p\ll_L R(N)^p$ 个 $j<N$ 上失败。取 $p=3$ 时 $V_3(j)=H+s_j$。若 $H\equiv0\pmod3$，每个有效的 $j$ 均有 $s_j=0$；若 $H\equiv2\pmod3$，则 $s_j=1$。稀少的一色至多占 $E_3$ 位，由至多 $R(N)$ 个连续区间覆盖。对第一种情形将二次无理数的区间覆盖界用于 $X$，对第二种用于 $-X$ 的互补小数位，并各自补上位置 0。于是 $N\ll_L R(N)(1+E_3)\ll_L R(N)^4$。[适用于二次无理数及其补码的区间覆盖](quadratic-uniform-gap-templates.md)

以下设 $H\equiv1\pmod3$。式 (2) 在模 3 下给出 $s_j=1-s_{\lfloor j/3\rfloor}$。在模 11 下，$10^{-i}\equiv(-1)^i$。若 $I_N$ 内的变位只有同一种奇偶性，取其共同符号 $\epsilon=(-1)^i\in\{1,-1\}$（无变位时任选），在整个 $I_N$ 上有
$$ V_{11}(j)=c+\epsilon s_j\pmod{11}.$$
因为每过一次变位，两边增量同为 $\epsilon(s_j-s_{j-1})$，常数 $c$ 只须在环带左端确定。

置 $A=\lceil N/100\rceil$，以下可设 $N\ge300$，使 $66A<N$。记 $U=\{c,c+\epsilon\}\subset\mathbb F_{11}$。若 $U\ne-U$，则 $U\cap(-U)$ 至多含一个值。对整数 $i\in[A,6A)$，以 $j=11i$ 用 (2)，父、子下标均在 $I_N$ 中。除至多 $E_{11}$ 个 $i$ 外，$V_{11}(i)$ 都在该交集内。若交集为空便有 $5A\le E_{11}$。若交集为单点，除这批例外，所有这些 $s_i$ 都取同一值。再对 $i\in[A,2A)$ 比较 $s_i,s_{3i}$，得到 $A\le 2E_{11}+E_3$。两种情形都给 $N\ll_L R(N)^{11}$。

余下 $U=-U$。因域的特征为 11，取负交换 $U$ 内两个不同的值。因此对 $p=3$ 和 $p=11$，只要 $j$ 与 $\lfloor j/p\rfloor$ 都在 $I_N$ 中，各自除去至多 $E_p$ 个例外便有
$$s_j=1-s_{\lfloor j/p\rfloor}. \tag{3}$$

## 在同一环带比较两种缩尺

写 $g(x)=(-1)^{s_{\lfloor x\rfloor}}$。在 $0\le y<1$ 取 $F(y)=g(A3^y)$，以 $F(y+1)=-F(y)$ 延拓到长度 2 的圆周，并在圆周上使用归一化 Lebesgue 测度。$F$ 只取 $\pm1$，跳点数为 $O(R(N))$，包括延拓处的跳点。置 $\gamma=\log 11/\log 3$，则
$$ \|F(\cdot+\gamma)+F\|_2^2\ll_L R(N)^{11}/N. \tag{4}$$
确实，对 $0\le y<1$ 写 $x=A3^y$，先比较 $g(11x)$ 与 $-g(x)$。再将 $11x$ 连除 $\ell=\lfloor y+\gamma\rfloor\in\{2,3\}$ 次 3，落回 $[A,3A)$。所有中间点均在 $[A,33A)$。对每个实数 $z$ 有 $\lfloor z/p\rfloor=\lfloor\lfloor z\rfloor/p\rfloor$，所以一次比较失败时 $z$ 落在至多 $E_p$ 个单位区间内。每步的 $z$ 都是 $A3^y$ 的正的常数倍且 $z\ge A$，故 $dy=dz/(z\log3)$ 给出 $O(E_p/A)$ 的例外测度。在有效点上，逐次反色给 $F(y+\gamma)=(-1)^\ell g(11x/3^\ell)=g(11x)=-F(y)$。另一个半圆由反周期得到同样的误差，证明 (4)。

令 $\widehat F(n)$ 为基 $e^{\pi iny}$ 的 Fourier 系数。反周期使偶频全为零，Parseval 给出总能量 1。平移 $v$ 时，只有跨过跳点的 $y$ 会改变函数值，因此 $\|F(\cdot+v)-F\|_2^2\ll R(N)|v|$。对 $0\le v\le1/K$ 取平均，所有 $|n|\ge K$ 的乘子 $|e^{\pi inv}-1|^2$ 的均值都至少为 $2-2/\pi$。故取 $K=\lceil C R(N)\rceil$、$C$ 为充分大的绝对常数后，$1\le |n|<K$ 的奇频至少承载一半能量。

由 Matveev 的对数线性形式界，对固定的 3、11 存在绝对常数 $c,\mu>0$，使 $|n\log11-v\log3|\ge c(1+|n|)^{-\mu}$，其中 $n\ne0$，$v$ 取最接近 $n\gamma$ 的奇整数。该形式因 3、11 乘法独立而非零，且 $|v|\ll 1+|n|$。于是 $|e^{\pi in\gamma}+1|\gg K^{-\mu}$ 对上述低频一致成立。再次用 Parseval，(4) 左端至少为 $c'K^{-2\mu}$。这给出 $N\ll_L R(N)^{11+2\mu}$，并以 $\eta=1/(11+2\mu)$ 完成 (1)。[Matveev，定理 2.1 与推论 2.3](https://www.mathnet.ru/eng/im314)

## 沿变化次数很少的前缀列

若 $N_j\to\infty$ 且 $R(N_j)=N_j^{o(1)}$，任取固定 $0<\theta<1$。对一切充分大的 $j$，**每个**整数 $N_j^\theta\le M\le N_j$ 的环带 $I_M$ 都含奇位与偶位变位各至少一次。否则 (1) 和单调性给 $R(N_j)\ge R(M)\ge c_L N_j^{\theta\eta}$。同一推理对 $R(N_j)=O(N_j^\delta)$ 及 $\theta\eta>\delta$ 也成立。

取 $M=\lfloor N_j/100^a\rfloor$ 的不交环带，保留下端仍不小于 $N_j^\theta$ 的各带。在 $[N_j^\theta,N_j)$ 中，每一种奇偶性的变位因而各有至少 $(1-\theta)\log N_j/\log100-O(1)$ 次。这个计数约束同一条真实数位流，容许不同环带内的具体变位位置各自变化。
