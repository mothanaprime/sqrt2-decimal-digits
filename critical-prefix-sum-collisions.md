# 平方根在二进制位置和中有多少重复表示？

令 $a(N)$ 为 $\sqrt2$ 的前 $N$ 个二进制小数位中 1 的个数，置 $c_*=\sqrt{8/\pi}$。存在常数 $c_1>0$，使每个充分大的 $N$ 都满足
$$
 \max_{1\le n\le N}\big(a(n)-c_*\sqrt n\big)\ \ge\ c_1 N^{1/6}. \tag{1}
$$
特别地，无穷多个 $n$ 满足 $a(n)\ge\sqrt{8n/\pi}+c_1 n^{1/6}$。这给 Dubickas 的上极限下界一个正的次项。平方根主项的系数仍为 $\sqrt{8/\pi}$。换成任意正非平方整数 $m$ 的平方根同样成立，常数和起算位置可以依赖 $m$。[Dubickas，定理 3](https://doi.org/10.2298/AADM180720014D) · [每个前缀的二进制下界](binary-sqrt2-fourier-liminf.md)

## 有限集合的短差与重复和值

设 $B\subset[1,N]\cap\mathbb Z$，$u_s$ 是 $s=x+y$ 的无序表示数，允许 $x=y$。记
$$
 L=\sum_s(u_s-1)_+,\qquad
 m_d=\#\{x:x,x+d\in B\},\quad M=\max_{d\ge1}m_d .
$$
因此一个有 $j\ge1$ 种表示的和值对 $L$ 贡献 $j-1$。取 $h,T\ge1$ 为整数，令 $S=\sum_{1\le d\le h}m_d$ 和 $P=\sum_{1\le d\le h}m_d(m_d-1)$。有
$$
 \binom M2\le L,\qquad
 P-S\le2TL+\frac{L^2M^2}{4T^2}. \tag{2}
$$

固定 $d$，从 $D_d=\{x:x,x+d\in B\}$ 取 $x<y$。和值 $s=x+y+d$ 有外侧表示 $\{x,y+d\}$ 和内侧表示 $\{x+d,y\}$。外侧表示的较小端是 $x$，内侧表示的较小端 $\min(x+d,y)>x$。同一和值的每种无序表示由其较小端唯一确定，故较小端最大的那一种必不在此映射的像内。给定 $d,s$ 和外侧表示可以恢复 $x,y$，于是每个 $s$ 至多收费 $(u_s-1)_+$ 次。求和得 $\binom{m_d}2\le L$。这项系数可以取到，例如 $B=\{1,2,3\}$，$d=1$ 时两侧均为 1。

对每个 $s$ 定义 $C_s=B\cap(s-B)$。若 $x,y\in D_d$ 且 $x\ne y$，把有序对 $(x,y)$ 送到 $s=x+y+d$ 和 $C_s$ 中的短对 $\{x,x+d\}$。它的两端之和不同于 $s$。逆向给定 $s$ 和任一对 $z<z'$ 属于 $C_s$，满足 $z'-z\le h$ 和 $z+z'\ne s$，便取 $d=z'-z,x=z,y=s-z'$。这给 $P$ 一个精确的双计数。

在 $u_s\le T$ 的和值上，每个这样的短对从 $s$ 的两种不同无序表示中各选一个端点，最多有 $4\binom{u_s}2$ 种。累计至多 $2TL$。剩下的和值称为重和值，共有 $k\le L/T$ 个。把各重和值内部所有短对合并为一个集合，至多得到 $S$ 个不同短对。落在 $j$ 个集合中的短对，其额外计数 $j-1\le\binom j2$。故重和值的总计数至多为
$$
 S+\sum_{s<t\ \mathrm{重}}\binom{|C_s\cap C_t|}{2}
 \ \le\ S+\binom k2\binom M2.
$$
这里 $x\in C_s\cap C_t$ 给出 $s-x,t-x\in B$ 这一对，故 $|C_s\cap C_t|\le m_{t-s}$。结合轻和值的贡献即得 (2)。这个估计容许在少数和值上出现很大重数。

## 每个有平方根下界的数列都满足幂次估计

设无限数列 $A\subset\mathbb N$ 的计数函数在所有充分大的 $x$ 满足 $A(x)\ge c\sqrt x$，其中 $c>0$ 固定。对 $B=A\cap[1,N]$ 的上述统计有
$$
 L\sqrt M\gg_c N^{3/4},\qquad L\gg_c N^{2/3}. \tag{3}
$$
两式均对每个充分大的 $N$ 成立。适用范围包括任何已知有平方根阶下界的二次数的非零数位位置集。

取只依赖 $c$ 的大整数 $J$，令 $h=\lfloor N/J\rfloor$，$b_j=|A\cap((j-1)h,jh]|$，$1\le j\le J$。设 $H_J=\sum_{j=1}^J1/j$。分部求和与 $1-\sqrt{j/(j+1)}\ge1/[2(j+1)]$ 给
$$
 \sum_{j=1}^J\frac{b_j}{\sqrt j}
 \ge c\sqrt h\left(1+\sum_{j=1}^{J-1}(1-\sqrt{j/(j+1)})\right)
 \ge c\sqrt h\,(H_J+1)/2 .
$$
由 Cauchy 不等式，$\sum b_j^2\ge c^2 h H_J/4$。每块内的正差不超过 $h$，并且 $\binom b2\ge(b^2-1)/4$，故
$$
 S\ge\sum_{j=1}^J\binom{b_j}2\ge c^2h H_J/16-J/4 .
$$
先取 $H_J>80/c^2$，再取 $N$ 充分大，则 $S\ge4h$。又有 $P-S=\sum_{d\le h} m_d^2-2S\ge S^2/h-2S\ge8h\gg_c N$。于是 $L,M\ge1$。在 (2) 取 $T=\lceil(LM^2)^{1/3}\rceil$，得到 $N\ll_c L^{4/3}M^{2/3}$。第一式也给 $M\le1+\sqrt{2L}$，先给出 $L\gg_c N^{3/5}$。可以用以下剥离方法把第二项提升到 $N^{2/3}$。

### 重复和值图的三步路

给 $B$ 上两点 $x,y$ 连边，当且仅当 $u_{x+y}\ge2$，允许 $x=y$ 的环。记 $\Gamma(x)=\{y\in B:u_{x+y}\ge2\}$。每个重数 $u_s\ge2$ 的和值产生 $u_s\le 2(u_s-1)$ 条无序边。因此无序边数至多 $2L$，有向边数 $\sum_x|\Gamma(x)|$ 至多 $4L$，环在后者只计一次。

原集合满足 $A(jh)\ge c\sqrt{jh}$。以 $c/2$ 代替 $c$ 选上节的固定 $J$。取整数 $D=\max(1,\lceil8L/(c\sqrt h)\rceil)$，从 $B$ 删除 $|\Gamma(x)|>D$ 的点。删去的点数至多 $4L/D\le c\sqrt h/2$，所以保留集 $B'$ 在每个 $jh$ 的累计数仍至少为 $(c/2)\sqrt{jh}$。沿用上一节的分块估计，$B'$ 的短对总数 $S'$ 至少为 $4h$。在 $B'$ 上重算步长重数 $m'_d$；步长 $d\le h$ 且 $m'_d\le2$ 的短对总共至多 $2h$。

给定其余任一对 $(x,x+d)$，另取两个不同于 $x$ 的不同起点 $y,z$，使 $y,y+d,z,z+d$ 都在 $B'$。以下三步全沿重复和值图的有向边：
$$
 x\longrightarrow y+d\longrightarrow z\longrightarrow x+d.
$$
例如 $x+(y+d)=(x+d)+y$，因为 $d>0$ 且 $x\ne y$，两种无序表示不同。后两步分别交换起点 $y,z$ 和 $z,x$ 即可。不同短对有不同的有序首尾，因此至少有 $2h$ 条三步路。实际上每个短对都给出 $(m'_d-1)(m'_d-2)$ 条不同的路，路径的首尾确定 $d,x$，中间两点确定 $y,z$。对每条有向中边 $(v,w)$，首尾各至多有 $D$ 种选择，于是
$$
 2h\le 4LD^2
 \ll_c L(1+L/\sqrt N)^2 .
$$
这里 $h\asymp_c N$。若 $L<\sqrt N$，该不等式对充分大 $N$ 矛盾；否则 $L^3\gg_c N^2$，得到 (3)。

还有一条独立的推法。每个保留起点 $x$ 对于同一正差的每个其他保留起点 $y$ 都有不同的坏邻点 $y+d$，故 $M'=\max_{d>0}m'_d\le D+1$。应用已证的 $L'\sqrt{M'}\gg_c N^{3/4}$，再用 $L'\le L$，也得 $L\gg_c N^{2/3}$。两个证明都只需要固定网格上的前缀下界。

### 任给定阶的共同邻点

把 $B'$ 放在二分图的两侧，从左侧 $a$ 向右侧 $w$ 连边，当且仅当 $u_{a+w}(B)\ge2$。固定 $k\ge2$。这张图存在至少
$$
 \gg_{c,k}\frac{N^{3/2}}{L}
$$
个 $K_{2,k}$ 副本。副本指定左侧两个点和右侧 $k$ 个点，各侧内部互异。若 $L=O(N^{2/3})$，便对每个固定 $k$ 都有 $\gg_{c,k} N^{5/6}$ 个副本，隐常数也依赖 $O$ 中的常数。

选取依赖 $c,k$ 的 $J$，使剥离后的 $S'\ge(k+3)h$。属于 $m'_d\le k+1$ 的短对至多 $(k+1)h$ 个。若 $m'_d\ge k+2$，可从该步长的起点中取互异的 $a,b,z_1,\ldots,z_k$，所有步长这样的配置共 $\gg_k h$ 个。把每个配置送到左侧 $a,b$ 及右侧 $z_1+d,\ldots,z_k+d$，交换起点给出全部 $2k$ 条坏边。固定两侧点集后取 $a<b$，则 $a+d,b+d\in B'$ 将 $d$ 的选择限制为至多 $m'_{b-a}\le D+1$ 种。一旦给定 $d$，右侧各点原来的起点都能恢复。忽略两侧排列只损失 $2k!$ 的固定倍数。因此至少有 $\gg_k h/(1+D)\gg_{c,k}N^{3/2}/L$ 个不同副本。$k=2$ 已经强制许多四环。进一步提高无条件碰撞指数需要控制这些关联的总量，或再次使用平方恒等式。

## 任意有限前缀离处处恰好一种表示有多远？

任取 $A\subseteq\mathbb Z_{\ge0}$，可以在每个 $N$ 重新挑选。记 $u_s(A)$ 为 $s$ 的无序二项表示数，允许两项相同。存在绝对常数 $c_0>0,N_0$，使每个 $N\ge N_0$ 都有
$$
 \sum_{s=1}^N |u_s(A)-1|\ge c_0 N^{2/3}. \tag{3a}
$$
这统计缺失的和值与多出的**表示**：有 $r\ge2$ 种表示的单个和值贡献 $r-1$。因此 (3a) 对异常和值的个数本身没有同阶断言。

取 $n=\lfloor N/2\rfloor$，$B=A\cap[1,n]$，用上节 $c=1/2$ 选择固定的 $J$，置 $h=\lfloor n/J\rfloor$。记 $Z=\#\{1\le s\le N:u_s(A)=0\}$。若 $Z\ge h/2$，则左端已是 $\gg N$。否则，对 $x=jh$、$1\le j\le J$，$[1,x]$ 内至少有 $x-Z\ge x/2$ 个不同的和值。两项都不超过 $x$；即使 $0\in A$，用前 $x$ 个正位置上的 $b=|A\cap[1,x]|$ 个标记及 0 所得的无序对至多 $\binom{b+2}{2}$ 个。因此 $b\ge\sqrt{x}-2\ge\sqrt{x}/2$ 对这些网格点同时成立。式 (3) 的证明只用这些网格点的累计数，套在 $B$ 上即得 $L(B)\gg n^{2/3}$。$B$ 的全部和值在 $[1,N]$，且加入 $A$ 的其余位置只会增加重复表示。两种情形合并即得 (3a)。同一证明若保留 $B$ 的最大正平移重叠 $M$，还给左端 $\gg N^{3/4}/\sqrt{1+M}$。

## 平方进位如何保留这些重复表示？

现在 $A$ 为 $\sqrt m$ 小数位中写 1 的位置，$p=\lfloor\sqrt m\rfloor$。已有全前缀下界给 $A(N)\gg_m\sqrt N$。在本节用 $u_s$ 计整个 $A$ 的表示，令 $r_s=2u_s-\delta_s$，其中 $\delta_s=1$ 当且仅当 $s=2i$ 且 $i\in A$。令 $q_s=r_s+2p\mathbf1_A(s)$。对 $j\ge0$ 定义
$$
 T_j=\sum_{h\ge1}2^{-h}q_{j+h}.
$$
由 $(\sqrt m)^2=m$，$T_j$ 为正整数，$2T_{s-1}=2u_s-\delta_s+2p\mathbf1_A(s)+T_s$。对 $s\ge1$，除 $\delta_s=1$ 外 $T_s$ 为偶数，故 $T_s\ge2-\delta_s$。代入递推给 $T_{s-1}\ge u_s+1-\delta_s$。取 $u_s=0$ 时另用 $T_{s-1}$ 自身的奇偶下界，得到对每个 $s\ge1$
$$
 T_{s-1}-2\ \ge\ (u_s-1)_+-\delta_s-\delta_{s-1}-\mathbf1_{s=1},\qquad \delta_0=0.
$$
对 $1\le s\le N$ 相加，$\sum_{s\le N}q_s=\sum_{s\le N}T_{s-1}+T_0-T_N$。边界 $T_N\ll_m A(N)+1$ 来自 $r_{N+h}\le A(N)+h$ 和几何级数。对 $B=A\cap[1,\lfloor N/2\rfloor]$，全部和值至多为 $N$，其余标记只会增加重数。故
$$
 R(N):=\sum_{s\le N} r_s\ \ge\ 2N+L(B)-O_m(A(N)+1)
 \ \ge\ 2N+c_2 N^{2/3}-O_m(A(N)+1) \tag{4}
$$
对充分大的 $N$ 成立，$c_2>0$。这是从无序表示回到整数平方所需的一步。

## 从位置对总数回到数位个数

令 $D=\max_{0\le n\le N}(A(n)-c_*\sqrt n)_+$。考虑正测度 $\mu=\sum_{i\in A,\ i\le N}\delta_i$，以及在 $[0,N]$ 上分布函数为 $c_*\sqrt t+D$ 的测度 $\beta$，后者在 0 有质量 $D$。对所有 $0\le t\le N$，$\mu([0,t])\le\beta([0,t])$。对非负单调递减函数求积时，右侧总是较大，这可从分层积分直接看出。两次应用于二重积分的核 $\mathbf1_{x+y\le N}$，得
$$
 R(N)\le (\beta*\beta)([0,N])
  =\frac{\pi c_*^2}{4}N+2c_*D\sqrt N+D^2
  =2N+2c_*D\sqrt N+D^2. \tag{5}
$$
连续项用 $\int_0^N x^{-1/2}(N-x)^{1/2}\,dx=\pi N/2$。若 $D>\sqrt N$ 则 (1) 已成立；否则 $A(N)\le(c_*+1)\sqrt N$、$D^2\le D\sqrt N$。在 (4) 中 $L(B)\gg_m N^{2/3}$，故 $O_m(\sqrt N)$ 的边界误差最终至多为 $L(B)/2$。把 (4) 与 (5) 比较，得到 $D\gg_m L(B)/\sqrt N$。两种情形合并，在 $M$ 表示前 $\lfloor N/2\rfloor$ 位的最大非零平移重叠时，有
$$
 D\gg_m \max\big(N^{1/6},\ N^{1/4}/\sqrt M\big).
$$
由于此下界趋于无穷，取得最大值的下标也趋于无穷，且该下标至多为 $N$，故得到开头的无穷尺度结论。早期位置对的贡献可单独估计。以本次 $N^{2/3}$ 的余项代入该截断估计，可以在 $\delta_m N^{7/9}\le n\le N$ 内取得见证。[见证下标的定位与连续长度](digit-prefix-limits-tradeoff.md)

## 文献与核验

Alon、Moitra、Sudakov 的定理 3.9 用同类三步路从诱导匹配推导二分图的缺边数下界。在本题，把端点放进 $B$ 的两个拷贝，只保留其和值有唯一无序表示的边。同一步长的保留边构成诱导匹配，因为不同起点交换终点后给出重复表示。该定理假设整个图可由足够大的诱导匹配覆盖。这里的网格只保证部分短差有足够多的起点，故上文对这部分作局部剥离和三步计数。对于固定的重复次数 $k\ge3$，每个步长有 $m'_d\ge k$ 的短对至少给 $(k-1)(k-2)$ 条路。这加强数值预算，目前得到的幂次仍为 $2/3$。[Alon、Moitra、Sudakov，定理 3.9](https://doi.org/10.4171/JEMS/398)

Pikhurko 定理 3 对有限 quasi-Sidon 和集给 $|B|\le(1.863\ldots+o(1))\sqrt N$，其定义允许 $L=o(|B|^2)$。Cilleruelo 定理 3.2 处理几乎所有**差**互异的无限数列，他在导言单独列出对和值的相应未决情形。式 (3) 的 $N^{2/3}$ 仍与 $L=o(N)$ 相容。Ding、Krause、Sándor、Sun、Zhang 的幂数补集工作在第三节同样区分表示的第一与第二矩，并使用共同邻居计数。这里的 (2) 使用同一集合 $B$ 同时担当两个加数，以及重和值之间的平移交集。不同数论输入所容许的结论须分别核对。[Pikhurko 原文](https://doi.org/10.1016/j.disc.2006.05.003) · [Cilleruelo 原文](https://matematicas.uam.es/~franciscojavier.cilleruelo/Papers/quasi-Sidon%20-%20greedy%20-%20solo%20A-A.pdf) · [Ding 等人的现行稿](https://arxiv.org/pdf/2512.15407)

运行 `python3 critical_prefix_sum_collisions.py` 可对 $[1,11]$ 的全部 2047 个非空子集逐一计算，遍历 $1\le h\le11$ 与 $1\le T\le\max_s u_s$，共 52,206 组。$P$ 的双计数、固定差估计、逐重和值交集计数及 (2) 的数值全部吻合。另在 9,326 组顶点剥离阈值下逐条检查三步坏边路、最大保留差重数、$4LD^2$ 的路数上界以及 $k=2,3$ 时每个 $K_{2,k}$ 副本的步长原像数。[穷举程序](critical_prefix_sum_collisions.py)

Lean 对任意有限指标族证明了重和值并集的重复项上界。具体取 $C_s=B\cap(s-B)$，形式化证明中的单射 $x\mapsto s-x$ 将 $C_s\cap C_t$ 送进步长 $t-s$ 的起点集，并得到短对总数加 $\binom k2\binom M2$ 的重行估计。另有两条定理核验轻行的 $2TL$ 预算与重行数 $kT\le L$。对于新的三步法，Lean 另证明三个不同起点交换产生三条重复和值边、从带标记起点到三步路的映射为单射，以及指定中边的全体三步路数至多为有向中边数乘 $D^2$。从剥离阈值与前缀密度推出幂次，以及平方进位的衔接，在本文给出。[有限集合的 Lean 证明](Formal/DecimalBlocks/PairCollisionExcess.lean)
