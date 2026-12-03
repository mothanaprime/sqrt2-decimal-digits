# 全部尺度上长 10^N/N^a 的乘数窗口

设 $D=10^N$，真实集合 $X_N$ 由 $x,2x,\ldots,34x$ 的前 $N$ 个小数位同时避开 7 定义。记 $Z_N(x)$ 为 $35x$ 的这 $N$ 位中 7 的个数。用 $|\cdot|$ 表示 Lebesgue 测度，$\varphi=(1+\sqrt5)/2$。存在固定 $a,c>0$，对**所有充分大的 $N$**、所有 $T\ge D/N^a$ 及所有整数起点 $M$，在 $M<k\le M+T$ 内有
$$
 \#\{k:\{k\sqrt2\}\in X_N\}
 =T|X_N|+O\left((T/D)\varphi^N E_N\right),\qquad
 E_N=\exp\!\left(-c\frac{\log N}{\log\log N}\right).
$$
另外对所有整数 $j$ 一致，
$$
 \#\{k:\{k\sqrt2\}\in X_N,\ Z_N(\{k\sqrt2\})=j\}
 = T|X_N\cap\{Z_N=j\}|+O\left((T/D)\varphi^N E_N/\sqrt N\right).
$$
因此 $G_N\ll 10^N/N^a$，短窗口计数的首项、中心极限和逐格局部极限均保留。这里的窗口比上一轮的 $D\exp(-c\log N/\log\log N)$ 短；$G_N\ll D^{1-\delta}$ 仍待证明。以下给出全尺度证明。另有独立的模周期方法，在去掉少数尺度后可把误差加强到 $O(N^{-c'})$。[原来的测度递推](finite-avoidance-multiplier-count.md) · [路径与 Poisson 求和](short-window-avoidance-law.md) · [典型尺度的模周期证明](pell-resonance-typical-scales.md)

## 两个独立频率不能同时有太少的变动位

先固定 $B\ge2,d\ge1$，在 34 倍问题中取 $B=100,d=18$。写 $m=\lfloor\log_B D\rfloor$、$\eta=1/(20(B+1))$，
$$ L(q)=\#\{1\le j\le m:\|dq/B^j\|>\eta\} .$$
给定任一固定 $A>0$，取 $R=N^A$。盒内整数向量满足
$$ |q|\le RD,\qquad |p-q\sqrt2|\le R/D .$$
充分大 $N$ 时，非零向量都满足 $|q|\gg D/R$。存在绝对常数 $\kappa>0$，使盒内所有 $L(q)<\kappa\log N$ 的非零向量都位于同一条过原点的有理直线。这里 $N$ 的阈值可依赖固定的 $A,B,d$。

**消去分子。** 取两个向量 $(P,Q),(p,q)$，令
$$ F=Pq-pQ,\qquad J=P^2-2Q^2,\qquad U=Pp-2Qq .$$
三量均为 $O(R^2)$，只须把 $P,p$ 写为 $\sqrt2 Q,\sqrt2 q$ 加上各自 $O(R/D)$ 的误差。若 $F\ne0$，则
$$ Z=d F(P-Q\sqrt2)=J(dq)-(U+F\sqrt2)(dQ). \tag{1}$$
其绝对值至多 $O_d(R^3/D)<1$，而另一实共轭满足 $|Z'|\gg_d D/R$。

**非零前缀的长度代价。** 对每个整数 $v=dq,dQ$，依次把 $v/B^j$ 舍入最近整数 $r_j$。用数字 $r_{j-1}-B r_j$ 展开整数，除最上项外每个系数绝对值至多 $(B+1)/2$，最上项系数 $O_{B,d}(R)$。相邻两层均贴近整数到 $\eta$ 时数字为零。于是 (1) 是至多 $2L(q)+2L(Q)+2$ 项的幂和。合并同指数、去掉零系数后写成
$$ Z=\sum_{i=1}^s z_i B^{e_i},\qquad e_1>\cdots>e_s\ge0,\qquad z_i\in\mathbb Z[\sqrt2]. $$
各 $z_i$ 的两共轭绝对值均有界于 $H=C_{B,d}(1+R)^3$。若有从最高项开始的前缀和为零，删掉**最后一个**这样的前缀。余和及其共轭均未变，每个剩余前缀都非零。由 $|Z'|\le 2HB^{e_1}$ 可知剩余最高指数仍有 $e_1\gg_B N$。

第 $i$ 个剩余前缀除以 $B^{e_i}$ 得到非零代数整数，其共轭模至多 $2H B^{e_1-e_i}$。范数是非零整数，故原前缀模至少 $B^{2e_i-e_1}/(2H)$。另一方面，它与 $Z$ 的差模至多 $2HB^{e_{i+1}}$，末项以后取 $e_{s+1}=0$ 仍成立。由 $|Z|<1$，
$$ e_1-e_{i+1}\le 2(e_1-e_i)+\log_B(6H^2).$$
从 $i=1$ 迭代至末项得 $e_1\le (2^s-1)\log_B(6H^2)$。于是
$$ 2L(q)+2L(Q)+2\ge s\ge (\log N-\log\log N-O_{A,B,d}(1))/\log2.$$
取例如 $\kappa=1/20$ 就排除了两个独立坏向量。

## 所有倍数的总误差

固定前文三位替换给出的任一常数 $c_0>0$。对足够小但固定的 $A>0$，上面整个盒都满足
$$
 \sum_{(p,q)\ne(0,0)} e^{-c_0 L(q)}\ll \exp\!\left(-c_1\frac{\log N}{\log\log N}\right). \tag{2}
$$
事实上，$L(q)\ge\kappa\log N$ 的部分直接用盒内点数 $O(R^2)$，贡献 $O(N^{2A-c_0\kappa})$。其余部分即使有许多向量，也都是同一条直线上的倍数。

在该直线上选一个坏倍数 $h_0q_0$，其中 $q_0$ 是本原整向量的第二坐标。其平衡数字共有 $O(\log N)$ 项。按长度 $(\log N)^4$ 的空档把这些项分簇。对每簇的截断使用 Matveev 估计，至少有 $\gg\log N/\log\log N$ 个簇。对于其他 $tq_0$，先在长空档上排除分母 $h_0$ 造成的非平凡素于 $B$ 的分数相位。对于剩余倍数，取共同整除条件，再把 $h_0$ 中支撑在 $B$ 的素因子上的部分吸收到位置偏移中。各簇给出同一变量的不同整数乘法，均在所需的小倍数范围内模 $B^k$ 单射，且不把非零倍数送到零。跨这些簇用 Hölder 不等式，单簇高矩中把零余数完全剔除，得到整条线的权重和 $O(\exp(-c_1\log N/\log\log N))$。[秩一求和的完整证明](norm-grouped-short-windows.md) · [Matveev 的原文](https://www.mathnet.ru/eng/im314)

## 从频率和到真实短窗口

在[原短窗口定理](short-window-avoidance-law.md)中，固定终点的真实 17 状态路径和 $B_f(q,t)$ 满足更直接的逐频率界
$$ |B_f(q,t)|\ll\varphi^N \exp(-c_0 L(q)-c_2 N\|9t\|^2). $$
这可由原证明取其两条独立上界的几何平均得到。每个 $L(q)$ 中的位置对都有一个相位离整至少 $\eta/2$。在核心外的位数达到 $L(q)/4$ 的路径先由路径计数节省 $e^{-c L(q)}$；剩余路径的核心中仍有正比例的这些位置对，可取互不干扰的三位块作相消。对全部频率还可省去第一项指数，仅用高斯界。

令 $u=T/D$，先取 $N^{-a}\le u\le1$。取平滑参数 $N^{-a}$ 及盒半径 $R=N^{6a}$，其中 $a$ 足够小使 (2) 可用。盒内误差用 (2) 直接求和，盒外用八阶光滑衰减得 $O(N^{-20a})$，零频率的平滑误差为 $O(N^{-a})$（均相对于 $u\varphi^N$）。抽取任意给定的 $j$ 时，每项的 $t$ 积分再节省 $O(N^{-1/2})$，包括零频率的夹逼误差。对 $T>D$ 分成长度与 $D$ 同阶的整段相加，得到开头的结论。

同样结论适用于每个固定实二次无理旋转角 $\alpha$。若 $\alpha'$ 为共轭，令 $\Delta_i=p_i-q_i\alpha$。则
$$
 F\Delta_1=(\Delta_1\Delta_1')q_2-(\Delta_1\Delta_2')q_1,\qquad F=p_1q_2-p_2q_1 .
$$
清一个仅依赖 $\alpha$ 的分母，两个系数均为二次代数整数，且各处共轭为 $O_\alpha(R^2)$。非零 $F$ 时左侧的共轭仍然大。其余证明仅用二次范数和同域单位。把 $D$ 换为 $b^N$ 也只改变常数。配合原证明的两种护字填法，对每个固定 $b\ge3$ 和任意固定禁词 $w$，所有 $T\ge b^N/N^a$ 的连续乘数窗口中，前 $N$ 位避开 $w$ 的数目都是 $T A_N(w)b^{-N}(1+O(E_N))$，$A_N(w)$ 为实际合法词数。

新的缩短只涉及连续整数倍，固定 $\sqrt2$ 自身的十进制移位仍未得到同样的估计。全尺度误差中还保留着单条坏直线的 $E_N$，若需在全部尺度得到多项式相对误差，还须进一步控制这部分。

有限算术已由 [PellFrequencyLine](Formal/DecimalBlocks/PellFrequencyLine.lean) 核对，包括两频消元、前缀两共轭的范数下界、消去零前缀和迭代指数跨度。[RankOnePellFilter](Formal/DecimalBlocks/RankOnePellFilter.lean) 核对同一条直线上的单射、非零余数及带符号数字编码。Matveev 下界、分簇求和、路径相消和 Poisson 求和按文中所证组合。对正熵的任意有限禁词集也有同样的多项式窗口，包括二进制和非本原的有限状态图。[一般禁词集](binary-forbidden-short-windows.md)
