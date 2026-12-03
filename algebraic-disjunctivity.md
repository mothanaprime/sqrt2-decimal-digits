# 单个代数无理数的十进制是否包含一切有限字串？

对实数 $x$，按不以无限个 9 结尾的约定取小数部分，记 $T(x)=\{10x\}$。称其十进制展开具有 *disjunctivity*，如果每个有限十进制字串都出现无穷次。这等价于 $T$ 的轨道在圆周上稠密。事实上，每个词对应一个长度为 $10^{-k}$ 的半开区间，而任意开区间均含有整个这样的区间。稠密集删掉有限点仍稠密；反过来，若所有词仅已知至少出现一次，把任意指定词 $w$ 重复 $j$ 遍所得的词 $w^j$ 也会出现，从而 $w$ 的出现次数至少为 $j$。

问题须限于代数**无理**数，因为有理数的展开最终周期。这个猜想比 Borel 的正规性猜想弱，后者还要求每个 $k$ 位词的极限频率恰为 $10^{-k}$。就算只取 $x=\sqrt2$、只问数字 7，也仍是公开问题。[Adamczewski–Bugeaud，第 547 页](https://annals.math.princeton.edu/2007/165-2/p04) · [Bugeaud 关于“包含每个有限词”的表述](https://irma.math.unistra.fr/~bugeaud/travaux/FFNT.pdf)

## 将所有目标归约为逼近整数

写 $\|u\|=\min_{z\in\mathbb Z}|u-z|$。对全体实代数无理数，下列两个断言等价。

1. 每个数的十进制展开都包含一切有限字串无穷次。
2. 每个数 $\beta$ 都满足 $\liminf_{n\to\infty}\|10^n\beta\|=0$。

从第一条取任意长的零串即得第二条。要从第二条找回一个特定的 $k$ 位词，将它读作整数 $w$，保留长度 $k$ 和前导零。其对应区间是 $[w/10^k,(w+1)/10^k)$，内部的纯循环小数
$$
t=\frac{10w+4}{10^{k+1}-1}
$$
满足 $10^{k+1}t\equiv t\bmod1$。即使 $w$ 全为 0 或全为 9，$t$ 仍严格位于内部。令 $\beta=x-t$，它和 $x$ 生成同一个数域，也是代数无理数。从 $\|10^{n_j}\beta\|\to0$ 出发，把每个 $n_j$ 向上调至 $k+1$ 的倍数 $m_j$，最多多乘 $10^k$，仍有 $\|10^{m_j}\beta\|\to0$。于是 $\{10^{m_j}x\}\to t$，最终在这个词的区间中。对每个词分别应用即可。这个论证也适用于任意对减有理数封闭的数类，包括一个固定实数域内的所有无理数。[Lean 定理及代数性特化](Formal/DecimalBlocks/PeriodicTargets.lean)

对一个指定的 $x$，只知道它自身某个子列接近整数，可以读出长零串或长 9 串。为了读出别的词，上面的证明把逼近条件用在相应的 $x-t$ 上。以 7 为例，取周期 1 的 $t=7/9$；到区间 $[0.7,0.8)$ 较近的端点距离为 $1/45$。故任一位置单独满足
$$
\|10^n(x-7/9)\|<1/45
\quad\Longrightarrow\quad x\text{ 的小数点后第 }n+1\text{ 位为 7}.
$$
因此对 $\sqrt2-7/9$，只需在任意晚处跌破这个固定阈值就足以回答原问题。[Lean 的同一位置估计](Formal/DecimalBlocks/PeriodicTargets.lean)

这个归约明确了丢番图工具需要控制的方向。Ridout 对代数无理数给出的推论是对每个 $\varepsilon>0$，充分大的 $n$ 都有 $\|10^n\beta\|\ge10^{-\varepsilon n}$，它与 $\|10^n\beta\|\ge c>0$ 相容。事实上，始终与整数保持正距离的实数集合是 Schmidt 博弈的 winning 集，在实线上具有满 Hausdorff 维数 1，同时由几乎处处正规性知其 Lebesgue 测度为零。这里所需的是判定具体的代数点是否属于这个集合。[Ridout](https://doi.org/10.1112/S0025579300001182) · [Broderick–Fishman–Kleinbock，定理 1.2、1.3](https://people.brandeis.edu/~kleinboc/Pub/toraljournal.pdf)

这个目标还有一个可精确比较的数值。Dubickas 对**所有无理数**证明
$$
\liminf_n\|10^n\beta\|\ \le\ \tfrac12\prod_{j\ge0}(1-10^{-2^j})
=0.4454554455\ldots,
$$
而且在全体无理数上这个常数最优。对 $\beta=\sqrt2-7/9$，上一判据只需无穷次小于 $1/45=0.02222\ldots$。现有一般无理数定理与所需半径间的差距量化了要从代数性中获得的改进。这个数值界引用原文。[Dubickas 原论文](https://www.sciencedirect.com/science/article/pii/S0022314X0500168X) · [公式与最优性，Bugeaud 定理 3.12](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=80)

对代数无理数，可从临界 Thue–Morse 词的结构和首次重复定理进一步推出，距离**严格小于**上述乘积一半的位置有无穷多个。这一步仍允许下极限恰好等于该常数。对 $\sqrt2-7/9$，取半径 $9/20$，从第 0 步至第 $N$ 步的命中数至少为 $(\sqrt N-33)/66$，这个特例已完成 Lean 检验。固定半径可降至临界值之上任意近处，代价是次数下界中的常数会改变。[端点推导](supercritical-returns.md) · [随半径和次数变化的下界](quadratic-integer-returns.md) · [半径 $1/45$ 的熵判据](return-entropy.md)

## 子空间定理给原数的定量限制

记 $p_x(n)$ 为至少出现过一次的不同 $n$ 位词数，用 $r_x^{\rm first}(h)$ 表示首个含有两个相同 $h$ 位窗口的前缀长度（允许重叠）。下文用 $R_x(k)$ 表示各自出现无穷次的不同词数。

- Adamczewski–Bugeaud 用 Schmidt 子空间定理证明了每个代数无理数都有 $p_x(n)/n\to\infty$。2026 年 11 月 Stephan 的预印本定理 A 将普通复杂度的一个定量上极限加强到：每个 $\eta<1/2$ 都有 $\limsup p_x(n)/(n(\log n)^\eta)=\infty$。该预印本的外部 Lean 库没有在本项目中重编。[2007 年定理](https://annals.math.princeton.edu/2007/165-2/p04) · [2026 年预印本](https://arxiv.org/abs/2611.16536) · [预印本全文](https://arxiv.org/abs/2611.16536)
- Bugeaud–Kim 定理 10.4 给 $r_x^{\rm first}(h)/h\to\infty$，并给出对每个 $\eta<1/11$ 的 $\limsup r_x^{\rm first}(h)/(h(\log h)^\eta)=\infty$。这是前缀中两个相同窗口最早能出现在哪里的限制。[原文第 34 页](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=34)

这给出对少量数位误差也成立的结论。固定 $C\ge1$，取 $0\le i<j\le Cn$，分别比较从 $i,j$ 开始的 $n$ 位。令 $D_C(n)$ 为所有这些位置对中，不同数位个数的最小值，则
$$
D_C(n)\longrightarrow\infty,\qquad
\limsup_{n\to\infty}\frac{D_C(n)}{(\log n)^\eta}=\infty
\quad(0\le\eta<1/11).
$$
证明只需把两个窗口对齐，切成 $\lfloor n/h\rfloor$ 个互不相交的 $h$ 位小段。若 $r_x^{\rm first}(h)>(C+1)n$，每小段至少有一位不同。因此 $D_C(n)\ge\lfloor n/h\rfloor$。对任意固定 $K$ 取 $h=\lfloor n/(K+1)\rfloor$，由 $r_x^{\rm first}(h)/h\to\infty$ 可得最终 $D_C(n)>K$。要得第二式，任取常数 $M>1$，在无穷多个尺度 $h$ 上取 $r_x^{\rm first}(h)>4(C+1)Mh(\log h)^\eta$，再令 $n=\lfloor 2Mh(\log h)^\eta\rfloor$ 并用 $\log n\sim\log h$。Lean 检验了有限下界和第一式的组合推导。首次重复定理是显式的文献输入，对数幂推论采用这里的纸面证明。[Lean 推导](Formal/DecimalBlocks/HammingSeparation.lean)

即便把排除重复的强度大幅提高，也可能缺少 7。只从其余九个数字等概率、独立地选每一位。固定两个不同起点，要求某 $s$ 个对应位置相等的概率为 $9^{-s}$，即使窗口重叠也如此：各约束连接下标 $u$ 和 $u+d$，$d$ 为两个起点的差，故图是互不相交的路径，每条边施加一个独立的相等约束。若有至少一半数位相同，选出 $\lceil n/2\rceil$ 个相同位置，由并集界，概率至多 $2^n9^{-\lceil n/2\rceil}\le(2/3)^n$。再对至多 $O_C(n^2)$ 对起点求和。由 Borel–Cantelli，几乎必然对每个固定整数 $C$，充分大的 $n$ 都有 $D_C(n)>n/2$；每个无 7 词也几乎必然反复出现，故 $p_x(n)=9^n$。这些随机数几乎必然超越。这个对照直接检验了上面两类算术下界能否迫使某个具体词出现。

## 词复杂度还差多远

令 $h(x)=\lim_{n\to\infty}\log p_x(n)/n$，极限由 $p_x(n+m)\le p_x(n)p_x(m)$ 存在。每个固定 $k$ 都有
$$
k h(x)\le \log R_x(k).
$$
因为过了某个截点 $T_k$，前面出现有限次的 $k$ 位词都已消失。对任意长 $n$ 的窗口每 $k$ 位分组，得到 $p_x(n)\le T_k+R_x(k)^{\lfloor n/k\rfloor}10^{n\bmod k}$。所以若有指定 $k$ 位词只出现有限次，就有 $h(x)\le k^{-1}\log(10^k-1)$。特别地，若 $h(x)>\log9$，则十个数字都反复出现；$h(x)=\log10$ 当且仅当所有有限字串都反复出现。这里的熵描述出现过哪些词，允许其实际频率不同。模型中 $p_x(n)=9^n$ 的例子说明，一般复杂度下界与 $h(x)>\log9$ 之间还有指数级距离。[从实际小数到熵的 Lean 定理](Formal/DecimalBlocks/SingleOrbitLanguage.lean)

## 二次数域与齐性动力系统

词熵的具体数值也在有理仿射变换下保持。因而 $\sqrt2$ 与 $\sqrt2-7/9$ 的熵完全相同，对其中任何一个证明 $h>\log9$ 即足以推出原数反复出现 7。给出任意正下界需要突破已知的次指数尺度。负 Pell 的近邻对、乘法独立的联合轨道、同时有极强重复间距和零熵的构造分别见[二次方程的碰撞判据](word-entropy-quadratic.md)、[联合轨道所需的覆盖速度](entropy-coverage.md)与[零熵例子](entropy-tools.md)。

对 $a,b\in\mathbb Q$、$a\ne0$，$x$ 的十进制具有 disjunctivity 当且仅当 $ax+b$ 具有它。因此对单个实二次数域 $\mathbb Q(\sqrt d)$，证明一个无理元素具有此性质就等价于证明域内所有无理元素均具有它。一个证明先处理正整数倍。十倍轨道闭包若为全圆，其整数倍像也是全圆。若轨道不稠密，则它避开某个十进制开柱，因而其闭包为 Lebesgue 零测集：几乎每个点在十倍迭代下进入该柱，而轨道闭包正向不变。整数乘法是 Lipschitz 映射，零测集的像仍为零测集；这给出反方向。整数平移保持轨道，反射保持稠密，有理变换则可清分母。Lean 采用了同时处理整数乘法所有原像的直接稠密性证明。[有理仿射不变性的 Lean 定理](Formal/DecimalBlocks/AffineRichness.lean)

Aka–Shapira 给出真正使用二次性的一个等分布定理。对二次无理数 $\alpha$，取 $\{10^n\alpha\}$ 的连分数最终周期，在周期的每个相位各取一个点。随 $n\to\infty$，这组点的等权测度趋于 Gauss 测度 $dx/((1+x)\log2)$。所以在其**整个连分数周期中**，每个十进制开柱逐渐得到严格正的份额。十进制稠密性关心的是 $\{10^n\alpha\}$ 这个特定点，它甚至可能尚在连分数的周期前段。将周期平均转为对特定点的命中，是在这条路线上必须跨越的一步。[Aka–Shapira，定理 2.8](https://arxiv.org/pdf/1201.1280) · [期刊](https://doi.org/10.1007/s11854-018-0012-4)
