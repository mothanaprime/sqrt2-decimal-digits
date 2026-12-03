# 平移平方根的词熵与 Pell 模数中的近碰撞

令 $\beta=\sqrt2-7/9$，令 $p_\beta(k)$ 计标准十进制小数部分的不同 $k$ 位连续串，包括前导零。其词熵为 $h=\lim_k k^{-1}\log p_\beta(k)$。下面给出一个可用整数算术检验的充分条件，以及对它的一个无条件推进。

## 把词熵问题写成短区间中的模剩余计数

短滞后归约、乘数窗口的矩估计、定量非碰撞下界以及部分商有界的反例已汇集在[固定平方根的短弧计数](pell-short-arcs.md)。

对 $k\ge1$ 取 $N=10^k$，选负 Pell 解 $P^2+1=2Q^2$，其中 $P,Q>0$、$Q^2\ge10^{N+k}$。计算 $N$ 个剩余类 $P10^i\pmod Q$（$0\le i<N$）。记 $C_k$ 为有序下标对 $(i,j)$ 的个数，包括对角线，条件为有整数 $r$ 满足
$$
r\equiv P(10^j-10^i)\pmod Q,\qquad N|r|<2Q .
$$
则
$$
p_\beta(k)C_k\ge N^2.
$$

若第 $i,j$ 位置开始的两个词相同，两尾数落在同一个宽为 $1/N$ 的区间内。令 $a=10^j-10^i$。因 $9\mid a$，有 $\|a\sqrt2\|=\|a\beta\|<1/N$。又 $0<\sqrt2-P/Q=1/[Q^2(\sqrt2+P/Q)]<1/Q^2$，且 $|a|<10^N$。乘以 $Q$ 即得所需小剩余 $r$，并额外有 $Q\mid r^2+a^2$。因此只按后一个二次同余和短区间约束得到的点对上界也足够；复合模数可能引入额外的平方根。若各词在这些起点的计数为 $f_b$，同词的有序对数为 $E=\sum_b f_b^2$。Cauchy–Schwarz 给出 $N^2\le p_\beta(k) E$，上面的推出关系给 $E\le C_k$。[从真实十进制窗到计数不等式的 Lean 证明](Formal/DecimalBlocks/QuadraticEntropy.lean)

这个算术替换的损失可以估计。满足模条件的一对真实尾数的圆周距离小于 $3/N$，所以其 $N$ 等分桶的编号模 $N$ 相差最多 3。对各偏移 $t$ 用 $\sum_bf_b f_{b+t}\le\sum_bf_b^2$，得 $C_k\le7E$。因此若沿无穷多个 $k$ 有 $C_k\ll N^{2-\eta}$，则 $h\ge\eta\log10$。任意固定 $\eta>0$ 即足以得到正熵；要越过 $\log(5+\sqrt{21})$，这个判据需要 $\eta>0.9814822585\ldots$。该充分条件要求在第 $N$ 个起点之前看到这些不同词。[词熵极限的形式化](Formal/DecimalBlocks/SingleOrbitLanguage.lean)

也可只统计任意有限起点集 $S\subset[0,M]$，取 $Q^2\ge10^{M+k}$，使用相同模半径 $2Q/10^k$。此时 $|S|^2/C(S)$ 是词数下界。在所有 $S,M$ 和相应的负 Pell 近似上取上确界，该值介于 $p_\beta(k)/7$ 与 $p_\beta(k)$ 之间。取每个出现过的词的一个起点即给前一不等式，此时 $\sum_b f_b^2=|S|=p_\beta(k)$。故这个允许任取样本的整数公式能够恢复词熵的确切极限；固定 $S=[0,10^k)$ 的幂次估计仍是待证条件。

这个幂次节省也会解决前面研究过的一项乘数计数。若有任意 $\eta>0$ 如上，则 $h(\sqrt2)>0$，因为减去 $7/9$ 保持词熵。十进制词熵等于尾数轨道闭包的拓扑熵，删去轨道的游荡部分不改变该熵（也可用尾部反复词计算）。此前的正熵乘数定理于是给出，对每个固定词 $w$、每个 $\delta>0$，长度 $H$ 的任意乘数区间中，仅有限次出现 $w$ 的 $m\sqrt2$ 个数一致为 $o(H^\delta)$。所以仅证明正熵也已有独立于 $1/45$ 阈值的用途。[仿射不变性](word-entropy-affine.md) · [原有例外乘数推导](entropy-exceptions.md) · [Pell 计数到熵下界的 Lean 证明](Formal/DecimalBlocks/PellEntropyRate.lean)

## S 单位的最大公因数估计排除短周期

取 $K=\mathbb Q(\sqrt2)$、$\lambda=1+\sqrt2$，定义整数 $P_s,Q_s$ 使 $\lambda^s=P_s+Q_s\sqrt2$。对每个固定 $A>0$，
$$
\max_{1\le d\le As}\log\gcd(Q_s,10^d-1)=o(s).
$$
对任意整数 $d,s\ge1$，取 $u=\lambda^{4s},v=10^d$。这是一对固定有限素点集上的 $S$ 单位。二者乘法独立，因为范数 $N_{K/\mathbb Q}(u)=1$，而 $N_{K/\mathbb Q}(v)=10^{2d}$。Corvaja–Zannier 命题 2 因此保证，对任意 $\varepsilon>0$，除了有限多对之外，共同除数的对数高度至多为 $\varepsilon\max(h(u),h(v))=O(\varepsilon\max(s,d))$。其中用绝对对数 Weil 高度。

在 $\mathcal O_K/(Q_s)$ 中，$\lambda^s\equiv P_s$，而 $P_s^2-2Q_s^2=(-1)^s$，故 $\lambda^{4s}\equiv1$。所以整数 $g=\gcd(Q_s,10^d-1)$ 同时整除 $u-1,v-1$。上述共同除数的对数高度至少为 $\log g$，因为每个整除 $g$ 的有理素数处的有限赋值都贡献它在 $g$ 中的指数乘该素数的对数。取 $d\le As$ 并令 $\varepsilon\downarrow0$ 即得所述一致性。[Corvaja–Zannier 的命题 2，第 7 页](https://arxiv.org/pdf/math/0311030#page=7) · [原文](https://arxiv.org/abs/math/0311030)

在碰撞计数中，可取 $s\equiv1\bmod6$。此时 $s$ 为奇数，且 $\gcd(Q_s,10)=1$，这是因为 $(1+\sqrt2)^6=99+70\sqrt2$，故 $Q_{6m+1}\equiv(-1)^m\pmod{10}$。又 $\log Q_s=s\log\lambda+O(1)$，故最小满足规模条件的这类 $s$ 与 $N$ 同阶。于是得到两个无条件结论。

- $\operatorname{ord}_{Q_s}(10)/\log Q_s\to\infty$。否则沿某子列会有 $d=O(s)$ 使 $Q_s\mid10^d-1$，与最大公因数界矛盾。
- 对全部 $0\le i<j<N$，分数 $P_s(10^j-10^i)/Q_s$ 的最简分母都至少为 $Q_s^{1-o(1)}$，其中误差对所有下标对一致。这里 $\gcd(Q_s,P_s 10^i)=1$。

所以在所需规模上，精确重合最终全部消失，任何非对角差值都具有大分母。大分母分数仍可进入宽 $4/N$ 的短弧。这里缺少的是短弧中点对的幂次计数上界。

### 用二次性消除模数选择的歧义

若 $Q\ge N\cdot10^N$，则对全部 $0\le i,j<N$，Pell 计数的严格不等式等价于
$$
\|(10^j-10^i)\sqrt2\|<2/N.
$$
因此在这一范围内 $C_k$ 与所选的 Pell 解完全无关。设 $a=10^j-10^i\ne0$，$t=N|a|<Q$。负 Pell 方程给出
$$
2t^2-1 < (tP/Q)^2=2t^2-t^2/Q^2 < (t\sqrt2)^2=2t^2.
$$
$2t^2$ 不是整数平方。因此没有整数能夹在 $tP/Q$ 和 $t\sqrt2$ 之间，包括端点在内。当 $a$ 为负时取相反数，结论不变。这说明 $aP/Q$ 与 $a\sqrt2$ 在每个有理格点 $b/N$ 的同一侧，特别在每个 $m\pm2/N$ 的同一侧。$a=0$ 的对角项在两边都计入。这个充分尺度仍可取 $\log Q=O(N)$，保持前面的公因子估计可用。Lean 验证了对任意整数 $a$、整分子半径、$Q>N|a|$ 时的严格命中等价。[Pell 稳定性的 Lean 定理](Formal/DecimalBlocks/PellStability.lean)

## 对真实轨道的无条件间距估计

对于任意实代数无理数 $x$，设 $\Delta_x(M)=\min_{0\le i<j<M}\|(10^j-10^i)x\|$。则 $\log(1/\Delta_x(M))=o(M)$。若对某个固定 $\varepsilon>0$ 有无穷多个 $M$ 违背 $\Delta_x(M)\ge10^{-\varepsilon M}$，取实现最小值的两项及 $m=\lfloor\varepsilon M/2\rfloor$。如果两个尾数属于同一个 $m$ 位柱，就出现长度 $m$ 的重复词，第二个起点 $j\le M=O_\varepsilon(m)$，违反 Bugeaud–Kim 首次重复定理。否则连接两点的短弧跨过某条 $10^{-m}$ 格界；在位置 $i+m$ 有 $\|10^{i+m}x\|\le10^{m-\varepsilon M}$。由于 $m\le i+m\le M+m$，这与 Ridout 定理对每个 $\delta>0$ 给出的最终下界 $10^{-\delta(i+m)}$ 矛盾。这个证明也涵盖跨过 0 的弧。[Bugeaud–Kim 定理 10.4](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=34) · [Ridout 定理](https://doi.org/10.1112/S0025579300001182)

假如能对某个固定 $A>0$ 将间距提高到 $\Delta_\beta(M)\ge M^{-A}$，即使只沿无穷多个 $M$，每次取 $k=\lceil A\log_{10}M\rceil+1$ 就可找出 $M$ 个不同 $k$ 位词，推出 $h\ge(\log10)/A$。这一判据要求控制最小间距；上面的 $C_k$ 判据则允许少数极近的异常点对。

## 小尺度复算

表中使用满足 $Q_s^2\ge10^{N+k}$ 的最小 $s\equiv1\bmod6$，对剩余 $P_s10^i\pmod{Q_s}$ 排序并精确数出有序点对。最后一列仅给相应单一长度的词数下界。

| $k$ | $N$ | $s$ | $C_k$ | $\lceil N^2/C_k\rceil$ |
|---:|---:|---:|---:|---:|
| 1 | 10 | 19 | 54 | 2 |
| 2 | 100 | 139 | 474 | 22 |
| 3 | 1000 | 1315 | 4898 | 205 |
| 4 | 10000 | 13069 | 49590 | 2017 |

运行 `python3 pell_collisions.py` 可重算该表。[整数计算脚本](pell_collisions.py) · [Lean 的负 Pell 引理和前缀平方证书](Formal/DecimalBlocks/QuadraticEntropy.lean)

### 用二十二位格点数到一百万个起点

当 $Q^2\ge10^{N+L}$ 时，可以同时为所有这样的负 Pell 解给出严格计数区间。取 $L=22$ 和 $B=10^L$，用平方证书精确读取 $a_i=\lfloor B\{10^i\beta\}\rfloor$，$0\le i<N$。把 $P(10^j-10^i)/Q$ 的圆周距离乘 $B$，与 $a_i,a_j$ 在模 $B$ 圆周上的整数距离相比，两者相差严格小于 2。第一项误差来自 Pell 逼近，严格小于 1；第二项来自两个尾数的截断，其误差之差绝对值严格小于 1。平移 $7/9$ 在两个起点的差中抵消。

将整数格点排序，分别用半径 $2B/N-2$ 与 $2B/N+2$ 数圆上的有序点对（边界纳入）。两次结果若相等，夹在中间的严格 Pell 计数就已经确定。表中各行的上下界均相等，其中百万个起点的一行给出精确的 $C_6=5{,}002{,}236$。

| $k$ | 起点数 $N$ | $C_k$（含对角项） | $C_k/N$ |
|---:|---:|---:|---:|
| 1 | 10 | 54 | 5.4 |
| 2 | 100 | 474 | 4.74 |
| 3 | 1,000 | 4,898 | 4.898 |
| 4 | 10,000 | 49,590 | 4.959 |
| 5 | 100,000 | 501,016 | 5.01016 |
| 6 | 1,000,000 | 5,002,236 | 5.002236 |

计算使用 `python3 pell_collisions.py --grid-digits 22 1 2 3 4 5 6`，只需排序 $N$ 个二十二位整数。表中较强的模数大小条件仍允许选指数 $s\equiv1\pmod6$ 的 Pell 解。对六个词长得到的数值都在 $5N$ 附近。沿无穷多个尺度证明 $C_k=N^{1+o(1)}$ 将给出满词熵，任何固定的 $C_k=O(N^{2-\eta})$、$\eta>0$ 已够给出正熵；表中的有限行尚不能验证这些渐近条件。[精确计数脚本](pell_collisions.py) · [从幂次节省到真实熵下界的 Lean 定理](Formal/DecimalBlocks/PellEntropyRate.lean)

## 原数的 7 在指数边界处有一个次数判据

令 $G(M)$ 计 $\sqrt2$ 小数点后前 $M$ 位中 7 的个数，$N=10^k$。上面的同一个 $C_k$ 同时适用于未平移的 $\sqrt2$：相同窗口迫使 $\|(10^j-10^i)\sqrt2\|<10^{-k}$，可以直接使用原 Pell 剩余。若第 $T$ 位起已经没有 7，前 $N$ 个起点至多给出 $T+9^k$ 个不同的词，因此
$$
N^2\le (T+9^k)C_k.
$$
这说明只要 $\liminf_{k\to\infty}9^k C_k/N^2<1$，原数就有无穷多个 7；这里 $N^2/9^k=N^{2-\log_{10}9}$，允许幂指数取等号。在更细的尺度上，若 $N^2/C_k-9^k$ 沿某子列趋于无穷，同样足以排除最后一个 7。

还能直接估计前缀中的个数。前 $N$ 个起点里，窗口不含 7 的起点至少有 $(N-kG(N+k))_+$ 个，其中 $u_+=\max(u,0)$，因为一个 7 最多落入 $k$ 个窗口。只对这些起点使用同词碰撞的 Cauchy–Schwarz 不等式，可用的词最多有 $9^k$ 个，相关有序对仍包含在同一个 $C_k$ 中。因此每个 $k\ge1$ 都有
$$
(N-kG(N+k))_+^2\le 9^k C_k.
$$
特别地，在任一满足 $9^k C_k\le cN^2$ 的尺度上（$0<c<1$），有 $G(N+k)\ge(1-\sqrt c)N/k$。这把指数边界处的常数节省变成了近线性的数位出现次数下界。所需的无穷尺度常数节省仍待证明。[真实十进制前缀、避开 7 的窗口和带常数 1 的有限不等式](Formal/DecimalBlocks/PellSevenEndpoint.lean)

## 只求严格进入 $1/45$ 时的指数端点

令 $\lambda=5+\sqrt{21}$、$\mu=5-\sqrt{21}$。若自某处 $T$ 起所有尾数都避开半径 $1/45$，则在这个尾部可以读出的不同 $k$ 位词数至多为
$$
A_k=\frac{\lambda^{k+1}-\mu^{k+1}}{\lambda-\mu}.
$$
确实，由[三个状态的转移](return-entropy.md)合并对称的两个边界状态，从中性态出发的路径总数满足 $A_0=1$、$A_1=10$、$A_{k+2}=10A_{k+1}-4A_k$。加上 $T$ 以前的起点，给出 $p_\beta(k)\le T+A_k$，于是 $C_k\ge N^2/(T+A_k)$。故假如
$$
\liminf_{k\to\infty}\frac{C_k}{N^{\,2-\log_{10}\lambda}}
\;<\;\frac{\lambda-\mu}{\lambda}=\frac{2\sqrt{21}}{5+\sqrt{21}},
\qquad N=10^k,
$$
就已有无穷多个 $n$ 满足 $\|10^n\beta\|<1/45$。该判据在临界指数上仍可用，即使单由熵只能推出 $h(\beta)\ge\log\lambda$。这里的临界常数是此估计所给的充分界，未断言其最优性。允许词数的闭式、有限碰撞界和从严格小于临界常数推出实际无限命中的步骤已通过 Lean。[端点定理](Formal/DecimalBlocks/PellReturnEndpoint.lean)

还可以直接数命中。令 $H$ 为 $0\le n<N+k$ 中严格命中 $1/45$ 的位置个数，$u_+=\max(u,0)$。至多 $kH$ 个窗包含某个命中位置。其余窗自中性态可连续读 $k$ 位，因此只出现至多 $A_k$ 种词。将同词的碰撞下界用于这批起点，得
$$
(N-kH)_+^2\le A_k C_k.
$$
于是任一满足 $A_k C_k\le cN^2$、$0<c<1$ 的尺度都已有 $H\ge(1-\sqrt c)N/k$ 个真实命中，每个命中在原数给出一个 7。[前缀实际命中次数的 Lean 定理](Formal/DecimalBlocks/PellReturnEndpoint.lean)
