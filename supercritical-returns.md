# 十倍轨道在 Dubickas 临界半径内的返回

记 $\|u\|=\min_{z\in\mathbb Z}|u-z|$，设
$$
B=\tfrac12\prod_{j\ge0}(1-10^{-2^j})=0.4454554455\ldots,\qquad
H_c(N;\beta)=\#\{0\le n<N:\|10^n\beta\|<c\}.
$$
Dubickas 证明任意实无理数 $\beta$ 的下极限 $\liminf_n\|10^n\beta\|$ 至多为 $B$，并证明这个通用界最优。以下推论使用了代数性。[原论文](https://doi.org/10.1016/j.jnt.2005.07.004) · [常数的公式，定理 3.12](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=80)

- 每个实代数无理数都有无穷多个 $n$ 满足严格不等式 $\|10^n\beta\|<B$。若 $h_i$ 是递增排列的严格命中时刻，则 $\log h_{i+1}/\log h_i\to1$，从而 $H_B(N;\beta)/\log\log N\to\infty$。这些结论仍允许下极限等于 $B$。
- 对每个固定 $c>B$，每个实代数无理数在前 $N$ 步的返回次数都满足
  $H_c(N;\beta)\gg_{\beta,c}(\log N)^{3/2}/\sqrt{\log\log N}$，对所有充分大的 $N$ 成立。
- 取 $\beta=\sqrt2-7/9$，每个固定 $c>B$ 都有平方根次数下界。更一般地，$c$ 可以随位置趋于 $B$，下界取决于代数次数及趋近速度。[随动半径证明及二次特例](quadratic-integer-returns.md)

## 临界半径处的严格命中

设 $t_j$ 为整数 $j$ 的二进制表示中 1 的个数模 2。Thue–Morse 词满足 $t_{2^a+i}=1-t_i$（$0\le i<2^a$）。令 $\delta=t_1t_2t_3\ldots=11010011\ldots$。乘积展开给出 $\prod_{j\ge0}(1-z^{2^j})=\sum_{\ell\ge0}(1-2t_\ell)z^\ell$。所以 $B$ 的第 $i$ 个小数位恰为 $4+(1-t_i)$，而 $1-B$ 的第 $i$ 位为 $4+t_i$，$i\ge1$。

若从某个位置起都没有严格命中，所有尾数都在 $[B,1-B]$。此后的数字只能是 4 和 5。将每位减 4 后得到二元词 $s$，其每个移位都在字典序区间 $[\bar\delta,\delta]$ 内，其中横线表示逐位取补。Thue–Morse 的长 $k$ 片段至多跨两个长度 $2^{\lceil\log_2 k\rceil}$ 的代换块，各块只有两个可能的类型，故片段数为 $O(k)$。该词若有最终周期 $p$，则对所有充分大的 $k$ 都有 $t_{2^k-p}=t_{2^k}=1$，但 $2^k-p$ 的二进制是 $p-1$ 的 $k$ 位补码，其 1 的个数奇偶性交替。于是由 Adamczewski–Bugeaud 定理，其相应十进制实数为超越数。代数轨道的每一项均为代数数，故所有这些字典序条件均为严格不等式。[复杂度定理](https://annals.math.princeton.edu/2007/165-2/p04)

Glendinning–Sidorov 引理 4 表明，上述严格条件正好是其临界集合 $U_{q_c}$ 的条件。记
$$
w_j=t_1\cdots t_{2^j},\qquad B_j=w_j\bar w_j.
$$
由该文引理 12 可逐步读出一个词。若它从某个位置以 $w_j$ 开头（$j\ge1$），则后面 $2^j-1$ 位被强制为 $\bar w_j$ 的前 $2^j-1$ 位，下一位有两个选择。选 1 得 $w_{j+1}$，选 0 得 $w_j\bar w_j$。以 $\bar w_j$ 开头时逐位取补即可。任意非最终周期词都出现 11 或 00，这就给出 $w_1$ 或其补词作为起点。[Glendinning–Sidorov，引理 4](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/2001/0008/0004/MRL-2001-0008-0004-a012.pdf#page=3) · [引理 12 和命题 13 的延拓规则](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/2001/0008/0004/MRL-2001-0008-0004-a012.pdf#page=6)

具体地，在第 $j$ 级，每见到第一种选择就留在当前位置，把识别出的词长度翻倍，进入第 $j+1$ 级。见到第二种选择就向前消费一个 $2^j$ 位的块，再从相反取向继续读第 $j$ 级。若永远停在同一级，所得尾部周期，和无理性矛盾。若从某一级起每次都升级而不消费，则自同一位置起的尾部是整个 $\delta$ 或其补词，和严格端点条件矛盾。因此各级分别消费有限个 $r_j\ge0$ 块，其中无穷多个 $r_j>0$。这给出所需的临界结构，允许奇数个半块和各级取向的改变。[原文对临界集合的描述，刊页 541](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/2001/0008/0004/MRL-2001-0008-0004-a012.pdf#page=7)

记阶段长度 $\ell_j=r_j2^j$、起点 $S_j$，允许 $S_0$ 包含有限前缀。必有无穷多个非空阶段满足 $\ell_j\ge S_j/2$。否则从某处起 $S_{j+1}\le(3/2)S_j$，这与任意晚处存在长度至少 $2^j$ 的阶段且 $\ell_j<S_j/2$ 矛盾。对这些大阶段，若 $r_j\ge4$，取连续的前 $2\lfloor r_j/4\rfloor$ 个半块，它们后面紧接着有一份完全相同的副本，各长 $h=2^{j+1}\lfloor r_j/4\rfloor\ge\ell_j/4$。若 $1\le r_j\le3$ 且 $j\ge2$，令 $h=2^{j-2}$，则 $w_j$ 中从 Thue–Morse 原下标 $h$ 及 $2h$ 开始的两段，各长 $h$，均是 $t_0\cdots t_{h-1}$ 的补词。这两个相同的窗也存在于 $\bar w_j$，且 $h\ge\ell_j/12$。所以有无穷多个 $h\to\infty$，使原数前 $S_j+\ell_j\le 3\ell_j\le36h$ 位里已经有两个相同的 $h$ 位窗。

但 Bugeaud–Kim 定理 10.4 的逆否命题断言，对代数无理数，首次容纳两份相同的 $h$ 位窗所需的前缀长度除以 $h$ 趋于无穷。矛盾证明了严格命中无穷多次。[Bugeaud–Kim，定理 10.4](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=34) · [阶段长度及重复窗口的 Lean 推导](Formal/DecimalBlocks/CriticalStages.lean)

## 临界命中之间的间隔

把上面的读词过程截在有限安全区间 $[p,R)$，可得更强的计数结论。区间内每个起点的尾数皆在 $[B,1-B]$，所以区间内数位均属于 $\{4,5\}$。由 Bugeaud–Kim，对每个 $C>0$ 都存在 $n_C$，使任何一对相同的长度 $n\ge n_C$ 窗口的第二个起点都大于 $Cn$，起点从整个小数展开的第 0 位算起。

在 $m=p$ 从 $j=0$ 开始，$w_0=1$ 或其补词 0 总能匹配。始终保有一个从 $m$ 起已识别的长度 $2^j$ 的半块。当 $m+2^{j+1}\le R$ 时继续消费或升级。引理 12 在此只需要两个有限前缀比较。在起点 $m$ 与临界上端点比较，迫使下一半块前 $2^j-1$ 位按字典序小于或等于 $\bar w_j$ 的相应前缀。在 $m+2^j$ 与临界下端点比较，迫使同一前缀大于或等于它。因此两者相等。最后一位仍在区间内，必为 0 或 1，分别触发消费或升级。反向时交换上下界。对于 $j=0$，比较的前缀为空，也适用。一旦 $m+2^{j+1}>R$ 就停止，此时尚余的 $R-m$ 位少于已识别半块长度的两倍。每次升级前 $m+2^{j+1}\le R$，故所到达的最高级 $J$ 满足 $2^J\le R$（$R\ge1$）。

给定 $\varepsilon>0$。各级的消费段（含停止前最后一级）从 $S$ 起、长 $\ell$，只要 $\ell>6$，上一节的窗口构造即给出两个相同的窗，长 $h\ge\ell/12$，第二个起点至多 $S+\ell$。其中 $j=0,1$ 的非空短段若含至少四个半块，就用周期重复，否则长至多 6。对最后余段，设其起点为 $m$。当 $J\ge2$，在已识别的半块中取 $h=2^{J-2}$，两份相同的窗的第二个起点至多 $m+4h$，且 $R-m<8h$。当 $J<2$，余段长至多 4。统一地，每次推进的位置增量 $u$ 或者有界，或者有相同的长 $h$ 窗，满足 $u\le12h$，第二个起点至多 $S+12h$。在最后一次推进中 $S=m$。

取 $C>12+12/\varepsilon$。若 $h\ge n_C$，则 $Ch<S+12h$，所以 $u\le12h<\varepsilon S$。若 $h<n_C$，增量 $u$ 有只依赖于 $\beta,\varepsilon$ 的常数上界。于是存在常数 $A=A(\beta,\varepsilon)\ge1$，使每次推进都满足 $u\le\varepsilon(S+A)$，即 $S+u+A\le(1+\varepsilon)(S+A)$。从 $p$ 到 $R$ 至多推进 $J+2\le2+\log_2 R$ 次，得到
$$
R+A\le(p+A)(1+\varepsilon)^{2+\log_2 R}.
$$
对相邻的两个严格命中时刻 $h_i<h_{i+1}$，令 $p=h_i+1$、$R=h_{i+1}$。取对数，令 $i\to\infty$，便有 $\limsup_i\log h_{i+1}/\log h_i\le(1-\log_2(1+\varepsilon))^{-1}$，其中 $0<\varepsilon<1$。令 $\varepsilon\downarrow0$ 得该比值趋于 1。相邻项 $\log\log h_{i+1}-\log\log h_i$ 因而趋于 0，取算术平均得到 $\log\log h_i=o(i)$。夹在相邻命中之间的任意 $N$ 同样满足 $H_B(N;\beta)/\log\log N\to\infty$。这一证明也可独立推出无穷命中，因为若某个 $p$ 之后全都安全，取固定 $p$ 并令 $R\to\infty$ 即与上述不等式冲突。

Lean 中 `stages_force_early_repeats` 证明临界阶段必有早期重复窗，`finite_advance_control` 从窗口条件导出 $D u\le S+A$（$D$ 任取），`iterate_advance_control` 验证各级不等式的迭代。文献定理、从字典序条件读出有限阶段及最后的极限推导采用上述纸面证明。[Lean 文件](Formal/DecimalBlocks/CriticalStages.lean)

## 高于临界半径的有限图

以下取 $B<c<1/2$，更大的半径可以直接由单调性处理。取 $B<c'<c$，选 $k$ 使 $10^{-k}<c-c'$。用 $k$ 位词作为节点，保留其十进制闭柱与 $[c,1-c]$ 相交的节点，按相邻重叠 $k-1$ 位连边。保留的每个闭柱都在 $[c',1-c']$ 内。任意无限路径给出一个十进制展开，其所有尾数都在 $[c',1-c']$。若某个强连通分量内部有两条不同的出边，从分岔处沿两条边各取一条简单回路，任意衔接得到不可数多个不同的展开。其中必有无理数，这违反 Dubickas 的不等式。因此每个有环的强连通分量都只是一条简单有向环。任意一段留在图内的路径分成有限个周期段，以及它们之间共至多图节点数的过渡边。

若图有环，取所有简单环长度的公倍数 $L$。令 $a_n=\lfloor10\{10^n\beta\}\rfloor$。前 $N$ 步分成最多 $H_c(N;\beta)+1$ 段连续避开区间以及命中的单点。在每段中，除了距过渡边或段两端不超过 $L$ 的位置外，从第 $n$ 位到第 $n+L$ 位都来自同一周期，故 $a_n=a_{n+L}$。把越过 $N$ 的最后 $L$ 个起点也计入误差，两位不同的起点至多有 $O_c(H_c(N;\beta)+1)$ 个。若图无环，所有连续避开区间长度有界，返回次数已有正的线性下界。

## 代数性如何给出返回次数

令 $u_n=\{10^n\beta\}$、$D_n=u_{n+L}-u_n$。若 $a_{n+L}=a_n$，则 $D_{n+1}=10D_n$，所以 $|D_n|<1/10$。数 $y=(10^L-1)\beta$ 在位置 $n$ 的尾数为 $\{D_n\}$，其该位数字按 $D_n$ 的符号为 0 或 9。相邻两个位置均满足上述匹配时，其符号一致，对应的两个数字相同。故 $y$ 前 $N$ 位的相邻数字变化次数至多是 $a_n\ne a_{n+L}$ 的次数的两倍，加一个边界常数。另一方面，$y$ 仍为代数无理数。Bugeaud–Evertse 定理 3.1 给其变化次数 $\gg_y(\log N)^{3/2}/\sqrt{\log\log N}$，合并即得一般下界。[Bugeaud–Evertse 定理 3.1](https://irma.math.unistra.fr/~bugeaud/travaux/CugiEv1.pdf#page=4)

这一分解还控制局部回访。对每个固定 $\lambda>1$，区间 $[N,\lambda N]$ 中的命中数趋于无穷。否则沿某个 $N\to\infty$ 的子列，命中数有界，整个区间就能分成有界多个周期片段和单点，其中一个周期片段的长度至少是 $\varepsilon N$，$\varepsilon>0$ 固定。它从某个 $s\in[N,\lambda N]$ 起，匹配有限个周期相位之一。若该相位的小数值为 $r$，则 $\|10^s\beta-r\|\le 10^{-\varepsilon N}$。令 $D$ 为这些相位的公分母，即得 $\|10^s D\beta\|\le D10^{-\varepsilon N}$。这与 Ridout 对固定代数无理数 $D\beta$ 的下界矛盾。[Ridout 原论文](https://doi.org/10.1112/S0025579300001182) · [十进制幂分母的形式](algebraic-disjunctivity.md)

对于 $\sqrt2-7/9$，二次方程能进一步约束这些周期片段的数量。各环的数位及其分母、带符号整数的计数以及随动半径下界见[平移代数整数的次数估计](quadratic-integer-returns.md)。
