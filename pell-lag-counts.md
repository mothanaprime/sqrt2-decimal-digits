# 短弧碰撞中可以排除多少对

令 $x$ 为固定实代数无理数，$N=10^k$，$R>0$ 为固定数。记 $\|u\|$ 为到最近整数的距离，以严格不等式定义含对角的有序对计数

$$
C_{k,R}(x)=\#\{0\le i,j<N:\|(10^j-10^i)x\|<R/N\}.
$$

对所有充分大的 $k$ 有

$$
N^2-C_{k,R}(x)\gg_{x,R}N\frac{k^{5/2}}{\sqrt{\log k}}. \tag{1}
$$

同时，对任意固定 $0<\theta<1$，下式对 $1\le d\le N^\theta$ **一致**成立：

$$
\#\{0\le i<N-d:\|10^i(10^d-1)x\|\ge R/N\}
    \gg_{x,R,\theta} \frac{k^{5/2}}{\sqrt{\log k}}. \tag{2}
$$

式 (1) 的主项仍为 $N^2$。式 (2) 给出单个滞后必须遗漏的配对数量，允许滞后随 $N$ 增长。对 $x=\sqrt2$ 和项目中的 $C_k$ 取 $R=2$。稳定范围内，负 Pell 逼近和真实轨道逐对等价，故所得界也适用于该逼近。[短弧及稳定范围定义](word-entropy-quadratic.md) · [逐对等价的 Lean 证明](Formal/DecimalBlocks/PellStability.lean)

## 短弧里两个邻接时刻限制了整行

设 $S_z=\{0\le j<N:\|10^jx-z\|<r\}$，其中 $r=R/N$。若 $2|S_z|>N+1$，则 $S_z$ 中有两个连续整数 $i,i+1$。否则 $S_z$ 和 $S_z+1$ 不交，并集包含于 $\{0,\ldots,N\}$。连续两项给出

$$
\|9z\|\le10\|10^ix-z\|+\|10^{i+1}x-z\|<11r.
$$

所以 $j\in S_z$ 蕴含 $\|10^j(9x)\|<20r$。写 $B(Y,A,M)=\#\{0\le i<M:\|10^iY\|\ge A/N\}$，其中尺度 $N$ 固定。按 $z=10^ix$ 求和得到

$$
 C_{k,R}(x)\le N\max\{\lfloor (N+1)/2\rfloor,\,N-B(9x,20R,N)\}. \tag{3}
$$

此步对任意实数成立，涉及的圆周距离不受跨越 0 的影响。下面证明 $B(9x,20R,N)$ 的下界。

## 二次性可以排除哪一类集中

对 $x=\sqrt2$，取 $k$ 使 $20R/(9N)<1/90$。若 $S_z$ 包含两个相邻时刻，上一步表明有唯一十倍固定点 $a/9$（模 1，$a=0,\ldots,8$）满足 $\|z-a/9\|<11R/(9N)$。行内每一点距 $a/9$ 均小于 $20R/(9N)$。当 $1\le a\le8$ 时，$a/9$ 距十进制首位 $a$ 的区间两端至少 $1/90$，于是每个行内时刻的下一位都是 $a$。项目此前利用 $x^2=2$ 证明 $\sqrt2$ 前 $N$ 位与这八种恒位模板的 Hamming 距离至少 $\sqrt{N/22}-1$。故这八类行各至少遗漏 $\sqrt{N/22}-1$ 个时刻。剩下的集中位置是圆周上的 0，接近它时下一位可以是 0 或 9；上述 Hamming 估计分别计这两种数字的补集，不能直接用于该并集。[平方等式与恒位模板的已证估计](periodic-distance.md)

对半径 $R=2$ 可将上述二次性归结为一个只涉及原数的有限下界。令 $U_k$ 为前 $N$ 个起点中接下来的 $k-1$ 位既非全 0、也非全 9 的个数。对所有充分大的 $k$ 有
$$
 N^2-C_{k,2}(\sqrt2)\ \ge\ N\min\{\sqrt{N/22}-1,\ U_k\}.
$$
确实，未达到稠密门槛的行至少遗漏 $(N-1)/2$ 项。锁定在非零固定点的行使用平方等式给出的下界。锁定在零点的行中，每项到整数的距离都小于 $40/(9N)<10^{-(k-1)}$，故至少遗漏 $U_k$ 项。对行求和即得。例如，若沿某列尺度 $N^2-C_{k,2}=o(N^{3/2})$，则沿该列 $U_k=o(\sqrt N)$，几乎所有长度 $k-1$ 的窗都必须是全 0 或全 9。

## 恒位段末尾提供一串非碰撞时刻

设 $Y$ 为实代数无理数，$\xi=\{Y\}$ 的十进制记为 $a_1a_2\cdots$，$n_0=0<n_1<n_2<\cdots$ 为最大恒位段的右端点。写 $\ell_j=n_{j+1}-n_j$。固定 $A>0$，取固定整数 $c\ge1$ 使 $10^{c-1}\ge A$，令 $w=k-c$。任何右端点不超过 $M$ 的恒位段，其最后 $\min(w,\ell_j)$ 位的位号各减一，都给出 $B(Y,A,M)$ 中的时刻。

事实上，首位在 $1,\ldots,8$ 的小数与整数相距至少 $1/10$。首位若为 0，且从该处至本段结束还有 $t\le w$ 个 0，则接下来的非零位给出到整数的距离至少 $10^{-t-1}\ge A/N$。首位为 9 时，对 $1-\{10^iY\}$ 取逐位补数得到同样结论。各恒位段贡献的时刻互不重叠。因此

$$
 B(Y,A,M)\ge\sum_{n_{j+1}\le M}\min(\ell_j,w). \tag{4}
$$

## 适用于移动滞后的高度界

以下用 $D=[\mathbb Q(x):\mathbb Q]$。取 $Y=9x$，或 $Y=(10^d-1)x$。记 $H$ 为绝对乘法 Weil 高度，$h=1+\log H(9\xi)$。第一种情形 $h=O_x(1)$；第二种 $h=O_x(d+1)$，因为 $H(uv)\le H(u)H(v)$、$H(u+v)\le 2H(u)H(v)$ 及 $|\lfloor Y\rfloor|=O_x(10^d)$。减去整数和乘以非零有理数保持次数 $D$。

把第 $j$ 段之后的恒位无限延长，令 $q_j=10^{n_j}$、$p_j=9\lfloor q_j\xi\rfloor+a_{n_j+1}$。则

$$
 |9\xi-p_j/q_j|<9\,10^{-n_{j+1}}.
$$

对于 $j\ge1$，$p_j\bmod 10\equiv a_{n_j+1}-a_{n_j}\not\equiv0$，所以不同 $j$ 的 $(p_j,q_j)$ 两两不成比例。$j=0$ 的近似也满足上式。因为 $0\le p_j\le9q_j$，Liouville 不等式给出 $|9\xi-p_j/q_j|\ge(18H(9\xi)q_j)^{-D}$，从而

$$
 n_{j+1}\le D n_j+O_D(h). \tag{5}
$$

具体使用 Bugeaud–Evertse 的推论 5.2 还给出，存在常数 $K_D$，对每个 $0<t\le1$ 有

$$
 \#\{j\ge1:n_j\ge K_D(h+1/t),\ n_{j+1}/n_j\ge1+2t\}
      \ll_D t^{-3}\log(2/t). \tag{6}
$$

验证方法如下。对被计数的 $j$，$9q_j^{-1-2t}\le q_j^{-1-t}$，且 $q_j>\max(2H(9\xi),2^{4/t})$。在推论 5.2 中对 $9\xi$ 取 $S_1=\varnothing$、$S_2=\{2,5\}$，实位指数 $1+t$，另两个指数为 $\log 2/\log10,\log5/\log10$。这两个有限位条件由 $q_j=10^{n_j}$ 精确满足。推论给出 $O_D(t^{-3}\log(2/t))$ 条过原点的有理直线，每条至多一个 $(p_j,q_j)$。这里直接使用推论中对**分母** $q_j$ 的高度限制，有助于保留对不同 $d$ 的一致性。这也重述了原文引理 8.1 的证明。[Bugeaud–Evertse，推论 5.2](https://irma.math.unistra.fr/~bugeaud/travaux/CugiEv1.pdf#page=9) · [引理 8.1 及 Liouville 不等式](https://irma.math.unistra.fr/~bugeaud/travaux/CugiEv1.pdf#page=18) · [全文](https://doi.org/10.4064/aa133-3-3)

## 按相对长度估计恒位段

固定 $0<\theta<1$，设 $M=N$ 或 $M=N-d$ 且 $d\le N^\theta$，于是 $M\ge N/2$ 对充分大的 $N$ 成立。记 $V=N^{(1+\theta)/2}$。由上面的高度界 $h=o(V)$，且对所有允许的 $d$ 一致。取最小的 $u=n_a\ge V$ 和最大的 $v=n_b\le M$。由 (5)，$u\ll_D V$，$v\gg_D M$，于是

$$
 \sum_{a\le j<b}\log(n_{j+1}/n_j)=\log(v/u)\gg_\theta\log N. \tag{7}
$$

若 $B=B(Y,A,M)\ge(\log N)^3$，所需下界已得。否则，所有满足 $\ell_j<w$ 的短段在 (7) 中总共贡献至多 $\sum\ell_j/V\le B/V=o(1)$，其中求和只取这些短段。故 $\ell_j\ge w$ 的长段仍贡献 $\gg_\theta\log N$。设长段有 $J$ 个，$u_j=\ell_j/n_j$；(5) 给出 $u_j=O_D(1)$，亦知 $J\to\infty$。

令 $\tau=(\log(2J)/J)^{1/3}$。因为 $J\le N$ 且 $V\ge\sqrt N$，有 $V\ge K_D(h+2/\tau)$ 对充分大的 $N$ 一致成立。用 (6) 取 $t=s/2$，$\tau\le s\le1$，得到 $\#\{j:u_j\ge s\}\ll_D s^{-3}\log(2/s)$；这里及下式只计上述 $J$ 个长段。对 $s\ge1$，用 $s=1$ 的界。用每个 $u_j$ 下方区间的长度积分，得到

$$
\begin{aligned}
 \sum_j \log(1+u_j)&\le\sum_j u_j
 \ll_D J\tau + \int_\tau^1 s^{-3}\log(2/s)\,ds +1\\
 &\ll_D J^{2/3}\big(\log(2J)\big)^{1/3}.
\end{aligned}
$$

结合 (7)，有 $J\gg_{D,\theta}(\log N)^{3/2}/\sqrt{\log\log N}$。反解时可先分出 $J\ge(\log N)^2$，剩余情形满足 $\log(2J)\ll\log\log N$。最后由 (4) 得 $B\ge wJ\gg_{x,A,\theta} k^{5/2}/\sqrt{\log k}$。取 $Y=9x$ 并代入 (3) 得 (1)；取 $Y=(10^d-1)x$、$M=N-d$、$A=R$ 得 (2)。

## Lean 检验范围

`lock_center` 用带整数见证的圆周距离给出常数 20。`consecutive_of_dense` 处理有限前缀的端点。`pairs_bound` 证明含对角有序对的逐行估计 (3)。`mixed_block_away` 还验证了 (4) 所用的数位事实：开头 $w$ 位只要不全是 0 或全是 9，到整数就至少相距 $10^{-w}$。游程的计数、(5)–(7)、子空间定理的应用以及最终的渐近推导采用上面的书面证明。[PellLagCounts.lean](Formal/DecimalBlocks/PellLagCounts.lean)
