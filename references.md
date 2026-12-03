# 文献与定理索引

公开版只提供书目信息和外部链接。页码对应研究时使用的版本，出版版与预印本的分页可能不同。

**局部窗口与不可避免词集。** Moser、Tardos 的变量型局部引理适用于自由十进块的循环窗口，重叠位置决定依赖图。Champarnaud、Hansel、Perrin 的定理 1 给出与循环共轭类数相等的最小不可避免等长词集，用来检验仅依靠窗口赋值个数的推导能走多远。[Moser–Tardos](https://arxiv.org/abs/0903.0544) · [Champarnaud–Hansel–Perrin](https://www-igm.univ-mlv.fr/~perrin/Recherche/Inevitables/CHP/Unavoidable.pdf) · [本项目的两尾求和应用](forbidden-word-lag-scale.md)

**有限状态语言的极值。** Jeffrey Shallit 的 *Numeration Systems, Linear Recurrences, and Regular Sets* 给出有界逐长度词数的正则语言分解。项目在固定个长度为 $d$ 的数位块上同时求整条圆周的最大孔及端点，再利用此分解推出最终精确多项式。论文中的结构引理和本项目的间隙归约可以分别核对。[作者版引理 3](https://cs.uwaterloo.ca/research/tr/1991/32/ns.pdf) · [出版版本](https://doi.org/10.1006/inco.1994.1076) · [项目证明](regular-language-dilation-gaps.md)

- Barnes 与 Swinnerton-Dyer 研究平移整数格点上的非齐次二次型最小值。Pinner 研究固定斜率与偏移的非齐次逼近常数。周期词的首个乘数涉及有符号范数和不对称的两侧容差，并按离散词长采样。[Barnes–Swinnerton-Dyer 原文](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/5756-11511_2006_Article_BF02392288.pdf) · [Pinner 原文](https://www.numdam.org/item/JTNB_2001__13_2_539_0/) · [基于 Pell 单位的词长分布](periodic-target-first-hit.md)

- A. Stöhr，*Gelöste und ungelöste Fragen über Basen der natürlichen Zahlenreihe. I*（1955），§2，第 43–44 页，给出整数 $h$ 阶加法基计数函数的 Gamma 上极限界。Nathanson 的定理 4 重述其常数。在数位问题中，应用该比较要先从代数方程证明真实位置和的局部卷积下界。Dubickas 定理 3 给出平方根的二进制上极限，Vandehey 的报告第 12 页提出用多重表示改进进位计数。[Stöhr 原文第 43 页](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0194:00000047/full/1250,/0/default.jpg) · [第 44 页](https://gdz.p.sub.uni-goettingen.de/iiif/image/gdz:PPN243919689_0194:00000048/full/1250,/0/default.jpg) · [Nathanson 定理 4](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=10) · [Dubickas 定理 3](https://doiserbia.nb.rs/img/doi/1452-8630/2019/1452-86301900014D.pdf#page=3) · [Vandehey 报告第 12 页](https://www.irif.fr/~numeration/uploads/Main/vandehey_2010518.pdf#page=12) · [数位应用](critical-digit-profile-stability.md)

- Ana Zumalacárregui Pérez 的博士论文 *Congruence problems and questions regarding sequences* 第 5 章、印刷页 107 和定理 27，讨论在单位区间上要求 $f*f\ge1$ 时的质量下确界及其与多重加法基的关系。支撑放宽至整个实轴时，项目中的二重正测度质量下确界恰好等于作者的 $\gamma=\lim_{\alpha\to\infty}\gamma(\alpha)$。数位位置另带固定单侧支撑 $[0,1]$，其有界密度裁窗逼近及临界可积指数见项目专文。[原文，第 107 页](https://www.icmat.es/Thesis/AZumalacarreguiPerez.pdf#page=117) · [等价证明、单侧变体与任意次数的证书](power-convolution-fourier-gap.md)

- Giorgis Petridis 的 *New Proofs of Plünnecke-type Estimates for Product Sets in Groups* 定理 3.1 给出有限和集增长估计。对适当的 $X'\subset X$ 取两次与 $Y$ 相加，得到 $|Y+Y||X|\le |X+Y|^2$，用于把两组短距离数位对变成大量不同的长距离和值。[论文](https://arxiv.org/pdf/1101.3507#page=7) · [平方根上的应用，第 (7) 式](algebraic-digit-sum-multiplicities.md)

- Bugeaud 的 *Distribution Modulo One and Diophantine Approximation* 第 8.7 节习题 8.5 给出 $\xi,A/\xi$ 的非零数位数乘积下界；取 $A=2,\xi=\sqrt2$ 两因子相等。Adamczewski 与 Faverjon 对任意固定进制和代数次数的有效个数下界、引理 5 的选位方法，是项目一般覆盖和表示重数证明的文献起点。[Bugeaud，印刷页 190](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=208) · [Adamczewski–Faverjon，页 2–3](https://comptes-rendus.academie-sciences.fr/mathematique/item/10.1016/j.crma.2011.12.002.pdf#page=2) · [项目推导](algebraic-digit-interval-covers.md)

- Matveev 的线性对数形式下界用于移动 Pell 范数。Bugeaud、Mignotte、Siksek 给出实代数数乘法型版本，在每个带符号的百进截断上应用后，累积得到短乘数窗口的统一频率估计。[Matveev 原文](https://doi.org/10.1070/IM2000v064n06ABEH000314) · [Bugeaud–Mignotte–Siksek 原文](https://annals.math.princeton.edu/2006/163-3/p05) · [项目推导](gap-rotation-resonances.md)

- van der Poorten 与 Shallit 的折叠引理用于构造受限数字且部分商有界的模板。Allouche 与 Shallit 记述了 Thue–Morse 词的无交叠性，用于构造小周期平移的例外。[折叠引理原文](https://www.numdam.org/item/JTNB_2002__14_2_603_0/) · [Thue–Morse 综述](https://cs.uwaterloo.ca/~shallit/Papers/ubiq15.pdf)
- Mosquera 与 Shmerkin，*Self-similar measures: asymptotic bounds for the dimension and Fourier decay of smooth images*（2018）。定理 3.1 用于固定整数前缀时平方相位的等分布。移动真实前缀的超对数窗口另用 Bugeaud–Evertse 的定量 Ridout 定理（推论 5.2）控制频率变化时的长近整区段。[定量 Ridout 原文](https://arxiv.org/pdf/0709.1560#page=9)[期刊原文](https://www.acadsci.fi/mathematica/Vol43/MosqueraShmerkin.html) · [平方相位](binary-tail-phase-tests.md)

- Bugeaud–Evertse 的定理 3.1 给出固定进制的相邻数位变化下界，推论 5.2 与第 8 节是本项目将下界统一到全部整数进制的输入。Kleinbock–Weiss 在自相似集上的满维相交定理用于同时具有大量同色位置和的坏逼近模型。[数位变化原文](https://arxiv.org/pdf/0709.1560) · [自相似集原文](https://people.brandeis.edu/~kleinboc/Pub/badjournal.pdf)
- Champarnaud–Hansel–Perrin 的定长不可避免词集定理给任意进制下的循环词类构造；Bell 研究规避语言的多项式增长。它们是预先选择少量两位或长词问题的组合文献。[不可避免词集](https://www-igm.univ-mlv.fr/~perrin/Recherche/Inevitables/CHP/Unavoidable.pdf) · [Bell](https://doi.org/10.1142/S0218196705002463)

- Bailey、Borwein、Crandall 与 Pomerance 用二进制位置的有序和表示研究代数展开，Adamczewski–Faverjon 给出一般整数进制非零位的有效下界。这提供了同色严格 $D$ 项和定理中两端数字的次数估计。[BBCP 原文](https://jtnb.centre-mersenne.org/articles/10.5802/jtnb.457/) · [Adamczewski–Faverjon 原文](https://comptes-rendus.academie-sciences.fr/mathematique/articles/10.1016/j.crma.2011.12.002/) · [严格位置和的推导](algebraic-digit-sums.md) · [非零位下界在间距问题中的作用](bounded-gap-switches.md)

- 十重位置和的平方和下界使用 Parseval 恒等式和十进制平方展开。表示函数差分与集合边界之间的相关文献有 Kiss–Sándor；全 9 参照的有界端点也可由严格无序表示数的均方定理排除。[Kiss–Sándor](https://arxiv.org/abs/1804.07560) · [Cao-Labora、Rué、Spiegel](https://arxiv.org/abs/1911.12313) · [十重平方和证明](weak-tenfold-energy.md)

- 对每一个指定长区间的词频，定性部分用 Ridout 的有限素数集逼近定理，密度一尺度的次数界用 Evertse–Ferretti 的定理 2.3 和命题 17.5。二元数字尾部上指定滞后的平方根界使用 Kaneko 的定理 2.1。[Ridout](https://doi.org/10.1112/S0025579300001182) · [Evertse–Ferretti](https://annals.math.princeton.edu/2013/177-2/p04) · [Kaneko](https://www.math.tsukuba.ac.jp/~kanekoha/b-aryexpansion%28revised%29.pdf#page=5) · [区间证明](local-dictionary-windows.md) · [滞后证明](weak-binary-blocks.md)

- 预先允许两个数字的窗口使用 Karhumäki 与 Shallit 的 *Polynomial versus Exponential Growth in Repetition-Free Binary Words* 定理 6，与 Bugeaud–Kim 的首次重复定理 10.4 结合。对在同一前缀多次出现的 $k+1$ 种词，另用 Bugeaud–Evertse 定理 3.1。对具体有向词 $17$ 的平方根下界使用 Kaneko 定理 2.1 在二次仿射像上的整除条件。[Karhumäki–Shallit](https://arxiv.org/abs/math/0304095) · [Bugeaud–Kim](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=34) · [Bugeaud–Evertse](https://arxiv.org/abs/0709.1560) · [Kaneko](https://www.math.tsukuba.ac.jp/~kanekoha/b-aryexpansion%28revised%29.pdf#page=5)

- 超对数窗口的指数和估计使用 Matomäki、Radziwiłł、Shao、Tao、Teräväinen 的 *Singmaster’s conjecture in the interior of Pascal’s triangle*，引理 4.1。该引理对增长的导数阶数保持一致常数。两对数下界把旋转步长限制在负幂范围内。[论文，引理 4.1 在 PDF 第 19 页](https://arxiv.org/abs/2106.03335) · [期刊版本](https://academic.oup.com/qjmath/article/73/3/1137/6563541) · [Matveev 原文](https://www.mathnet.ru/eng/im314) · [在 Pell 相位上的应用](fixed-h-superlog-arithmetic.md)

- 临界计数使用 Matveev 的两对数下界控制整数尺度之间的相位差异度；近时排斥和泊松极限的证明见项目正文。高精度早起点的定量上界用 Evertse–Ferretti 的定理 2.3；整族权重的改进另用 Stephan 2026 年预印本的定理 2.1。[Matveev 原文](https://www.mathnet.ru/eng/im314) · [Evertse–Ferretti 原文](https://annals.math.princeton.edu/2013/177-2/p04) · [Stephan 预印本](https://arxiv.org/abs/2611.16536) · [临界计数](fixed-h-critical-poisson.md) · [高精度例外尺度](fixed-h-late-advance.md)

- 在固定 $d=h$ 的问题中，Schlickewei 的多处子空间定理给出线性时间的精度障碍及多行间距；Shallit 的连分数结果提供一个偏商有界而在原题精度完全落空的具体对照。Pell 单位产生多个较弱精度见证的构造与对照中的三次下界见项目证明。[Schlickewei 原文](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [Shallit 原文](https://cs.uwaterloo.ca/~shallit/Papers/scf.pdf) · [共同单位缩放](fixed-h-simultaneous-lift.md) · [对照证明](fixed-h-orbit.md)

- Furstenberg 的两乘数轨道稠密定理给出固定 $d$ 任意精度单回返的刻画。Evertse、Schlickewei、Schmidt 对有限秩乘法群上非退化线性方程的定理 1.1，给出一条 Pell 单位轨道内所有见证的绝对上界。Bugeaud 在 *On the b-ary expansion of an algebraic number* 的引言中讨论 $\sqrt2$ 的反复出现数字数目。[Furstenberg 原文，第四部分](https://doi.org/10.1007/BF01692494) · [乘法群方程原文](https://arxiv.org/abs/math/0409604) · [Bugeaud 原文](https://irma.math.unistra.fr/~bugeaud/travaux/NbChang1.pdf) · [相应的数位推导](single-pell-lag-orbit.md) · [单位轨道与素数池](single-pell-spacing.md)

- Yann Bugeaud，*On the difference between squares and integral S-units*，Portugaliae Mathematica 83 (2026)，223–234，定理 1.2、推论 1.3 和 §3.2。给 $7/9$ 截断范数的最大素因子和移动截断估计提供直接文献背景；数域内每个分裂素数只占一个方向的专化及分母处理见专记。[论文](https://doi.org/10.4171/PM/2145) · [项目中的定理与优先性比较](shifted-norm-rough-part.md)
- J.-H. Evertse 与 R. G. Ferretti，*A further improvement of the quantitative Subspace Theorem*，Annals of Mathematics 177 (2013)，513–590。定理 2.3 和命题 17.5 允许稀疏频率的整系数满足对数高度小于扭曲高度节省的条件，用于从相邻乘数上的三个边缘词计数恢复源数的精确词频数。[原文](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf) · [高度范围与舍入证明](word-recurrence-covariance.md)


最近一次补充文献及其应用索引为 2026-11-30。文中的位数都从小数点后算起。比较倍数界时，先固定进制、数字块和无理数，再选一个正整数倍数。所有位置都用这同一个倍数。

三表示共用词对时，定性子空间定理用于排除至多十二项的稀疏频率；单回返到不同短词的显式版本只用 $\mathbb Q(\sqrt2)$ 的整数范数。任意目标轨道的覆盖界另用代数无理数的 $p(n)/n\to\infty$。[Schlickewei](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [Adamczewski–Bugeaud](https://annals.math.princeton.edu/2007/165-2/p04) · [同步平移的统一界](word-triple-periodic-centres.md) · [目标轨道界](word-triple-orbit-targets.md) · [显式范数传递](word-triple-fibres.md)

词库倍增比的算术输入来自有限素位子空间定理，四步计数为本项目的推导。具有递增间距的二进位词复杂度已有专门研究。这里还考察两标记词的十进制和，以及随机赋值后的逼近性质。[Schlickewei 原论文](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [Gheorghiciuc 的间距词论文](https://arxiv.org/abs/math/0512256) · [稀疏分离到和集的证明](word-library-sparse-transfer.md) · [标记词对照](polynomial-word-doubling-model.md)

在素数倍数的长词统计中，Evertse–Ferretti 的区间定理控制稀疏频率，Montgomery–Vaughan §17.2 给出所用的素数指数和界。Guibas–Odlyzko 的字串自相关描述重叠，Arratia–Gordon–Waterman 研究独立序列中的连串计数。[子空间定理原文](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf) · [素数指数和](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf) · [字串自相关](https://doi.org/10.1016/0097-3165%2881%2990005-4) · [连串计数](https://dornsife.usc.edu/msw/wp-content/uploads/sites/236/2023/09/msw-093.pdf) · [本项目的推导](prime-multiplier-word-laws.md)

关于移位系统避开开集后的词熵，Hare 和 Sidorov 研究了柱集之并与幸存子移位。项目对十进制周期中心所给的一族具体区间，直接构造有限状态图并计算其熵。[Hare–Sidorov 原文](https://www.aimsciences.org/article/doi/10.3934/dcds.2018255) · [周期中心的具体计算](shifted-seven-centers.md)

在全尺度范数分离中使用 Schlickewei 的多处子空间定理，选取最小维反例空间后对有界项数的十进幂和应用。定量数字精度分别给出已发表固定权版本及多权预印本版本。Kai 的素元模式定理仅用于随有限尺度批次改变的二次根与型。[Schlickewei 原文](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [截断消元](prime-window-truncated-moments.md) · [Evertse–Ferretti 原文](https://annals.math.princeton.edu/2013/177-2/p04) · [Stephan 预印本](https://arxiv.org/abs/2611.16536) · [Kai 定理 12.1](https://arxiv.org/html/2306.16983v5#S12) · [Pell 系数应用](prime-window-pell-ramp-content.md)

Rudin 给出圆周整数频率集的 $\Lambda(p)$ 框架。范数能量稿在端点频率及真实整数范数上使用 Littlewood–Paley 平方函数。关于一般二元型，Bugeaud、Evertse、Győry 研究给定有限素数集合在型值中的贡献，可与这里两幂差分母处的加法关系一并比较。[Rudin 期刊原文](https://iumj.org/article/1263/) · [Littlewood–Paley 原文](https://doi.org/10.1112/plms/s2-42.1.52) · [二元型值的 S-部分](https://arxiv.org/abs/1708.08290) · [本项目的能量与整族计数](prime-window-norm-energy.md)

## 时间块的共同标签与二次范数的素数筛

- Ben Green、Aled Walker，*Extremal problems for GCDs*，定理 1.1。令两集合相同、合格对比例为 1，得到区间中任意两数的最大公因数都大时的集合大小上界。本项目对整个时间块曾出现的标签取并集，再使用这个上界。[作者预印本](https://arxiv.org/abs/2012.02078) · [时间块的应用](prime-window-block-period-height.md)
- H. L. Montgomery、R. C. Vaughan，*The large sieve*（1973）。Brun–Titchmarsh 的等差类素数上界用于小素数幂模数，并与大素数幂上的整数计数合并，控制指数变化时小阶素数的倒数和。[作者版](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [加权证明](prime-window-order-sieve.md)
- Kenneth S. Williams，*Mertens’ theorem for arithmetic progressions*（1974），定理 1。对模 8 的两个分裂类应用乘积渐近式，结合每个好素数上的两个真正平方根与附加禁类的误差，得到随参数一致的双根上界筛。[作者版](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) · [平方权及局部密度](prime-window-ramp-factors.md)

## 十进旋转、素数值与指数预测

- NIST DLMF §3.3(i) 给出拉格朗日插值的基函数和恒等式。跨步长证明在几何节点的零点评价这一恒等式，另行证明统一清分母整数、大小及最小性。[DLMF 公式](https://dlmf.nist.gov/3.3.i) · [跨步长证明](prime-window-cross-stride-interpolation.md)
- Patrick X. Gallagher（1971），*A larger sieve*。短区间的进位差给出模数整除及绝对值两侧的估计。本项目的单合数模数幂整除由首一多项式基变换直接证明。[原论文](https://www.impan.pl/en/publishing-house/journals-and-series/acta-arithmetica/all/18/0/97714/a-larger-sieve) · [在实际范数上的使用](prime-window-prime-residues.md)
- Michel Laurent（2008），*Linear forms in two logarithms and interpolation determinants II*。刊页 328 推论 2 的加权参数使可约幂代换的底层素指数有绝对上界。一般线性对数形式用于真实平衡指数的有限型逼近。[Laurent 原文](https://www.impan.pl/shop/en/publication/transaction/download/product/82485#page=4) · [Matveev 原文](https://www.mathnet.ru/eng/im314) · [参数代入](prime-window-rich-power-branches.md)
- D. Ridout（1958），*The p-adic generalization of the Thue–Siegel–Roth theorem*。晚并窗中，分母的十进制部分与二次根的实逼近一起限制两份独立的同余关系。圆弧五行界和物理四环的排除另外给出证明。[Ridout 原文](https://doi.org/10.1112/S0025579300001339) · [短窗内的精确推导](prime-window-collinear-differences.md)

- Javier Cilleruelo、Moubariz Garaev 与 Ana Zumalacárregui 的模曲线格点估计，分别用于指数双投影的模双曲线和固定非退化二次型，平移允许逐块改变。[模双曲线定理](https://arxiv.org/abs/1007.1526) · [模二次型定理](https://arxiv.org/abs/1012.3569) · [应用范围](prime-window-beatty-curves.md)

## 私有大素因子、二次域与素数范数

- Carlo Sanna（2016），*The p-adic valuation of Lucas sequences*。公共高度证明只用 $v_m$ 在 2、5 处的赋值。十进制特例的展开证明和一般 Lucas 定理可交叉核对。[原论文](https://doi.org/10.1080/00150517.2016.12427821) · [十进制推导](prime-window-endpoint-height.md)
- D. Ridout（1958）与 H. P. Schlickewei（1992）。把单位指数折半后，实线性式和十进制两个有限位同时给出确切分式的高度下界。文中说明非本原点及坐标轴如何处理。[Ridout 原论文](https://doi.org/10.1112/S0025579300001339) · [Schlickewei 的数域子空间定理](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [在本项目中的代入](prime-window-exact-height-ridout.md)
- Peter Borwein、Tamás Erdélyi、Géza Kós（1999），*Littlewood-Type Problems on [0,1]*，定理 2.4 与 2.8。以模板因子对数的偶矩构造受限系数多项式，可把它在 1 处的零点重数界转成公共导子的分离深度。[作者全文](https://people.tamu.edu/~terdelyi/papers-online/PLMS.pdf) · [期刊](https://doi.org/10.1112/S0024611599011831) · [推导](prime-window-common-resolution.md)
- Antonella Perucca（2009），*Prescribing valuations of the order of a point in the reductions of abelian varieties and tori*。定理 3.1 给出具有指定互素约化阶的正密度素理想。在乘法群上应用于非挠点，并保留次数一的理想，能为任意固定修正词选出所需有理分裂素数。[原论文](https://arxiv.org/pdf/0712.2812) · [修正词选池](prime-window-periodic-gaps.md)
- Emmanuel Kowalski，*Amplification arguments for large sieve inequalities*，以及 Kenneth S. Williams（1974），*Mertens’ theorem for arithmetic progressions*。前者提供整区间的筛上界，后者估计分裂素数的局部因子乘积。[Kowalski 作者稿](https://people.math.ethz.ch/~kowalski/two-remarks-large-sieve.pdf) · [Williams 作者稿](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) · [实际紧链估计](prime-window-tight-chains.md)
- Jean Bourgain（2005），*Exponential sum estimates over subgroups of $\mathbb Z_q^*$, $q$ arbitrary*。作者稍后的短文在公式 (1) 明列任意模数、真正乘法子群和原始加法角色三个条件。约分后的差相位满足这些条件时可以控制任意固定多项式范围的分母。[原论文](https://doi.org/10.1007/BF02807410) · [2007 年公式 (1)](https://www.numdam.org/articles/10.1016/j.crma.2007.01.019/) · [在轨道上的应用](prime-window-template-differences.md)
- Jean Bourgain（2007），*Sum–product theorems and exponential sum bounds in residue classes for general modulus*。定理 2 要求在每个充分大的模数投影上控制每个纤维的质量。将不完整幂轨道按完整素数幂分块后可验证这一条件。原文在式 (2)–(3) 也给出了大提升时几乎无抵消的模素数平方例子。[原文定理 2](https://www.numdam.org/item/10.1016/j.crma.2007.01.019.pdf) · [对真实短滞后的推导](prime-window-subgroup-arcs.md) · [十进制完全既约行的平方模例子](prime-window-square-shadow.md)
- Kálmán Győry、Kunrui Yu（2006），*Bounds for the solutions of S-unit equations and decomposable form equations*。引理 2、3、5 和命题 4 对变化的二次域给出短差平方自由核的有效下界。[原论文](https://www.impan.pl/shop/en/publication/transaction/download/product/83173) · [参数代入及增长率](prime-window-short-side-heights.md)
- Jean Berstel、Aldo de Luca（1997），*Sturmian words, Lyndon words and trees*。最短周期的实际相位给出一个相邻数字上的有理机械词；模逆公式和真实数位匹配在研究笔记中直接推导。[作者稿](https://www-igm.univ-mlv.fr/~berstel/Articles/1997SturmianLyndonTrees.pdf) · [模逆和机械词](prime-window-mechanical.md)


- Peter Ungar（1982），*2N noncollinear points determine at least 2N directions*。非共线平面点的方向下界与每个有号平方类允许的斜率数配合，用于约束素数邻居产生的短差。短差的丢番图部分另用本索引所列的 Ridout 及 Bugeaud–Evertse 定理 5.1。[原论文](https://www.sciencedirect.com/science/article/pii/0097316582900450) · [在本项目中的用法](prime-window-short-squareclasses.md)

- Victor Shirandami，*Dense forests constructed from grids*。定理 1.1 是有限格并的定性判据，后续定量结论具有度量量词。Wojciech Banaszczyk 的欧氏格转移界可直接将本文元组的丢番图类型换算为能见距离。[Shirandami 原文](https://doi.org/10.1007/s00209-023-03331-5) · [Banaszczyk 原文](https://doi.org/10.1007/BF01445125)

- James Maynard，*Dense clusters of primes in subsets*。定理 3.2、3.4 和证明中的 (6.19)、(6.26) 给出指定区间内的素数簇计数，分别用于增长的簇和正比例的候选步长。[原论文](https://arxiv.org/abs/1405.2593) · [实际应用](prime-stride-interpolation.md)
- Faustin Adiceam、Yaar Solomon、Barak Weiss，*Cut-and-project quasicrystals, lattices and dense forests*。定义 5.1 与定理 5.2–5.3 给出一致丢番图元组及可见距离的联系，§8 提出显式例子的提问。[原论文](https://doi.org/10.1112/jlms.12534) · [各维数的构造与证明](uniform-diophantine-tuples.md)
- Pascal Molin、Aurel Page，*Computing groups of Hecke characters*，§5.2；William Duke，*Some problems in multidimensional analytic number theory*，定理 1.1。前者描述实二次域单位与有限、实特征的相容，后者给出固定模和变模的 Hecke 特征大筛。[Molin–Page 原文](https://arxiv.org/abs/2210.02716) · [Duke 原文](https://www.math.ucla.edu/~wdduke/preprints/some.pdf) · [本问题的导子比较](unit-window-joint-sieve.md)
- E. M. Matveev，*An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers. II*。两个代数数的对数线性形式下界约束斜率的连分数分母增长，从而可在全部尺度及正下密度的较优尺度估计短窗口。[原文](https://www.mathnet.ru/eng/im314) · [短窗口证明](unit-window-agreement.md)
- Pietro Corvaja、Umberto Zannier，*A lower bound for the height of a rational function at S-unit points*，命题 4。对 $(10^q,(3+2\sqrt2)^{2h})$ 应用，控制 $0<|h|\le Cq$ 时两指数重合的总层权。[原论文](https://arxiv.org/pdf/math/0311030#page=13) · [全文](https://arxiv.org/abs/math/0311030) · [短窗口计数](unit-window-agreement.md)
- Wataru Kai，*Notes on Mitsui’s Prime Number Theorem with Siegel zeros*，定理 3.1.1。在可增长模数的同余类与两嵌入的窄区域内计数素元，用来检验近似指定分母时仍能出现多少真素数。[原论文](https://arxiv.org/abs/2209.11816) · [用于精确单位指数](unit-window-resolution.md)
- Avinash Kulkarni、Niki Myrto Mavraki、Khoa D. Nguyen，*Algebraic approximations to linear combinations of powers*，定理 1.4；Veekesh Kumar，*On inhomogeneous extension of Thue-Roth’s type inequality with moving targets*。二者分别涉及低高度系数的幂和与固定代数平移，限定了同时数位尾部估计中线性情形的已知范围。[Kulkarni–Mavraki–Nguyen 原文](https://arxiv.org/abs/1511.08525) · [Kumar 原文](https://arxiv.org/abs/2102.05296) · [尾部多项式](algebraic-tail-vectors.md)

- J.-H. Evertse、R. Ferretti（2013），*A further improvement of the Quantitative Subspace Theorem*。定理 2.3 控制扭曲高度参数所在区间的数目及宽度，命题 17.5 给例外子空间的一致高度界。把时间尺度分层后可用于固定平方根的移动十进尾部，得到密度为 1 的结论。[Annals 原文](https://annals.math.princeton.edu/2013/177-2/p04) · [本项目的局部权与区间计数](prime-window-interval-scales.md) · [固定权和整族权的不同效果](prime-window-additive-precision.md)
- Jan-Hendrik Evertse，*An improvement of the quantitative subspace theorem*（1996）。本项目用带有限素位的子空间定理限制真实范数的大因子的周期数字段，并用数域版本排除过于接近有理方向的平衡生成元。[期刊原文](https://www.numdam.org/item/CM_1996__101_3_225_0/) · [五维向量](private-prime-digits.md) · [Pell 单位展开](private-prime-quadratic.md)
- Khale、O’Kuhn、Panidapu、Sun、Zhang，*A Bombieri–Vinogradov theorem for primes in short intervals and small sectors*，定理 1.1，计数短区间中 Hecke 角接近指定方向的素数。本项目将范围取为实二次域及零角中心。[作者原文](https://arxiv.org/abs/2008.09677) · [在二次表示中的应用](private-prime-quadratic.md)
- Jesse Thorner、Asif Zaman，*A unified and improved Chebotarev density theorem*，定理 1.4 及式 (1.4)。以固定基域上的窄射线类计数放宽第二坐标后可表示的素数，包含例外实零点的检查。[作者原文](https://arxiv.org/abs/1803.02823) · [导子与精确坐标](private-prime-sieve.md)
- Wataru Kai，*Linear patterns of prime elements in number fields*，2026 年 3 月修订版，定理 12.1 与注 12.3。对两个环整数变量上的有限族线性形式同时取素值，然后去除剩余度二和高次幂，用于变动二次根的有限表。[作者原文](https://arxiv.org/abs/2306.16983) · [本项目的有限表定理](private-prime-field.md)

## 固定数字与代数无理数

- Bugeaud–Evertse 的引理 5.3 给整数对的定量 Ridout 估计。Evertse–Ferretti 的定理 2.3 将合格高度限制在少量区间。两种计数分别用于控制真实尾数多早能逼近指定目标，也用于给十个固定平移的实际晚窗口计数。[Bugeaud–Evertse](https://arxiv.org/pdf/0709.1560#page=10) · [Evertse–Ferretti](https://annals.math.princeton.edu/2013/177-2/p04) · [本项目的局部形式与应用](lag-ridout-annuli.md)
- Kenyon、Peres、Solomyak 计算乘法下标限制 $x_nx_{2n}=0$ 的二进符号集维数。Haight 给出包含每个可数集的某个平移的零测度集。项目中的对象是所有间距共用的十进制检测目标，证明还给出精度与维数的关系。[Kenyon–Peres–Solomyak](https://arxiv.org/abs/1105.3441) · [Haight](https://doi.org/10.1112/S0025579300012493) · [十进制目标集](fixed-phase-uniform-detector.md)
- **Émile Borel（1909、1950）。** 1909 年的 *Les probabilités dénombrables et leurs applications arithmétiques* 给出几乎所有实数的正规性。1950 年的 *Sur les chiffres décimaux de √2 et divers problèmes de probabilités en chaîne* 专门讨论 √2，载于 *Comptes rendus* 230，591–593。今天常用的猜想形式是，每个实代数无理数在任意整数进制下都正规，所以每个长度为 $k$ 的十进制块应有极限频率 $10^{-k}$。1950 年一项的卷页由法国科学院目录核对，现代猜想表述可核对下面的 2007 年论文及 2023 年讲义。[1909 年原论文](https://doi.org/10.1007/BF03019651) · [法国科学院著作目录](https://www.academie-sciences.fr/pdf/dossiers/Borel/Borel_pubd1.htm)
- **Boris Adamczewski、Yann Bugeaud（2007）。** *On the complexity of algebraic numbers I. Expansions in integer bases*, *Annals of Mathematics* 165，547–565。第 547 页明确举出“√2 的十进制有无穷多个 7”这个公开问题。第 549 页定理 1 证明每个实代数无理数的 $p(k)/k\to\infty$，其中 $p(k)$ 计不同连续 $k$ 位块。只用有限字母表的一部分，块数仍能指数增长，因此该下界可与缺失某个数字共存。[期刊](https://annals.math.princeton.edu/2007/165-2/p04)
- **Michel Waldschmidt（2023，讲义）。** *The square root of 2, the Golden Ratio and the Fibonacci sequence*，第 24–25 张。第 25 张把指定十进制数字与指定实代数无理数的无穷次出现问题列作公开问题。关于 √2 是否至少有三种十进制数字各出现无穷次，另见 Bugeaud 的 *Expansions of algebraic numbers* 作者稿第 3–4 页。至少两种可由无理性直接推出。[Waldschmidt 讲义](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/sqrt2.pdf#page=25) · [讲义](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/sqrt2.pdf) · [Bugeaud 作者稿](https://irma.math.unistra.fr/~bugeaud/travaux/FFNT.pdf#page=3)

- **Marston Morse、Gustav A. Hedlund（1938）。** *Symbolic Dynamics*, *American Journal of Mathematics* 60，815–866。项目首页给出的反复出现词数下界采用经典复杂度论证，并直接证明删去末位的满射必有分支。[论文 DOI](https://doi.org/10.2307/2371264)

## 原数的重复、轨道与二次动力学

- Crochemore–Rytter 三平方前缀引理。若同一词有根长 $u<v<w$ 的三个平方前缀，且最短根为本原词，则 $u+v\le w$。项目对圆周上的有理近似使用两个固定十进制平移，将复制的滞后变成平方前缀。[原作者综述的引理 4](https://www.mimuw.edu.pl/~rytter/MYPAPERS/repet_survey.pdf) · [另一证明的全文](https://www.cas.mcmaster.ca/~franek/journals/jda2015.pdf) · [对短滞后的应用](short-lag-quadratic.md)
- Zeév Rudnick、Alexandru Zaharescu，*The distribution of spacings between fractional parts of lacunary sequences*。该文研究均匀随机共同乘数下的局部间距。项目限定下标差，并另外区分同起点的两次命中是否给出同一有理标签。[作者预印本](https://arxiv.org/abs/math/9912103) · [短滞后方差和双命中极限](short-lag-sieve.md)

- H. P. Schlickewei（1992），*The quantitative Subspace Theorem for number fields*，第 245–246 页阐述含有限位的子空间定理。项目用它排除有限个十进制幂的非零线性组合与整数的指数级贴近，再估计移动乘数区间的短弧矩。[原文](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [推导](pell-modular-counts.md)
- R. Kaufman（1980），*Continued fractions and Fourier transforms*。M. Queffélec 与 O. Ramaré（2003），*Analyse de Fourier des fractions continues à quotients restreints*。有界部分商集合上的 Fourier 幂衰减测度提供了在指定十进制位置插入长零段的出发点。[Kaufman](https://doi.org/10.1112/S0025579300010147) · [Queffélec–Ramaré](https://doi.org/10.5169/seals-66692) · [碰撞反例](pell-bounded-quotients.md)

- W. M. Schmidt（1970），*Simultaneous approximation to algebraic numbers by rationals*。定理 1 限制对若干线性无关代数坐标的同步有理逼近。分层数位构造用它使相同窗的间距超过窗长的任意固定幂。[期刊](https://doi.org/10.1007/BF02392334) · [项目推导](entropy-tools.md)
- P. Corvaja、U. Zannier，*A lower bound for the height of a rational function at S-unit points*，命题 2。对 $(1+\sqrt2)^{4s}$ 与 $10^d$ 应用公因子估计，可以排除早期 Pell 剩余因分母约去很大部分而产生聚集的一种机制。[作者稿](https://arxiv.org/abs/math/0311030) · [Pell 推导](word-entropy-quadratic.md)
- J. Bourgain、E. Lindenstrauss、P. Michel、A. Venkatesh，*Some effective results for $\times a\times b$*。定理 1.8 量化两种乘法独立的整数作用的联合稠密性。在本项目的词熵判据中，需要控制额外乘 2 的次数随词长增长的速度。[作者稿](https://math.huji.ac.il/~elon/Publications/Effective_Furst.pdf#page=3) · [全文](https://math.huji.ac.il/~elon/Publications/Effective_Furst.pdf) · [覆盖速度和熵下界](entropy-coverage.md)

- Paul Glendinning、Nikita Sidorov（2001），*Unique Representations of Real Numbers in Non-Integer Bases*，*Mathematical Research Letters* 8，535–543。引理 4 给出移位的字典序刻画，引理 12 与命题 13 的证明给出临界 Thue–Morse 词的逐级延拓规则。项目将该规则用于十进制的严格近整数回访。[原论文](https://archive.intlpress.com/site/pub/files/_fulltext/journals/mrl/2001/0008/0004/MRL-2001-0008-0004-a012.pdf) · [项目推导](supercritical-returns.md)
- Jean-Paul Allouche、Matthew Clarke、Nikita Sidorov（2009），*Periodic Unique Beta-Expansions: The Sharkovskiĭ Ordering*，*Ergodic Theory and Dynamical Systems* 29，1055–1074。引理 2.12、2.13 的降阶规则刻画了临界端点以内的周期型。应用到十进制的 4、5 两个数字后，周期长度是 2 的幂，周期点最简分母与 3 互素。[作者稿](https://arxiv.org/abs/0803.4439) · [次数下界中的应用](quadratic-integer-returns.md)

- Artūras Dubickas（2006），*On the distance from a rational power to the nearest integer*。对无理系数、整数底数的最近整数距离给出最优的上、下聚点界。底数 10 的下极限上界为 Thue–Morse 乘积 $\prod_{j\ge0}(1-10^{-2^j})/2$。[原论文](https://www.sciencedirect.com/science/article/pii/S0022314X0500168X) · [公式与最优性](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=80)
- Yann Bugeaud、Dong Han Kim，*A New Complexity Function, Repetitions in Sturmian Words, and Irrationality Exponents of Sturmian Numbers*。作者稿第 34 页定理 10.4 给的是首次容纳一对相同窗口所需的前缀长度。它同时提供趋于无穷的比值以及指数小于 $1/11$ 的对数幂上极限。[作者全文](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf#page=34) · [全文](https://irma.math.unistra.fr/~bugeaud/travaux/complsturm3ndRev1.pdf) · [汉明距离推导](algebraic-disjunctivity.md)
- Ralf Stephan，2026 年 11 月预印本 *The Evertse–Ferretti interval result for a set of weights, and the exponent 1/2 in three complexity bounds*，定理 A 对普通词复杂度给出 $p(n)>C n(\log n)^\eta$ 无穷多次，任意 $\eta<1/2$、$C>0$。定理 2.1 给同一形式集、多组不同局部权的统一高度区间。本文将它作为预印本输入用于全部尾部，也保留仅用已发表区间定理的版本。作者另提供 Lean 实现。[同时逼近的应用](prime-window-additive-precision.md) ·[预印本](https://arxiv.org/abs/2611.16536) · [作者的 Lean 定理](https://github.com/rwst/Subspace-Theorems/blob/30cdebcd87e4d990b3f08e1b3828b3bda7883c06/BugeaudEvertse2008/Additions/Theorem21Half.lean#L339-L341)
- Ryan Broderick、Lior Fishman、Dmitry Kleinbock（2011），*Schmidt’s game, fractals, and orbits of toral endomorphisms*，定理 1.2、1.3。取一维矩阵 $M=10$、目标为 0，得到十倍轨道始终远离整数的 winning 集。[期刊版全文](https://people.brandeis.edu/~kleinboc/Pub/toraljournal.pdf)
- Menny Aka、Uri Shapira（2018），*On the evolution of continued fractions in a fixed quadratic field*。定理 2.8 研究 $k^n\alpha$ 的连分数周期测度，$k$ 为固定整数、$\alpha$ 为二次无理数。第一个结论对 $k=10$ 给出整个周期在 Gauss 测度下的等分布。[期刊](https://doi.org/10.1007/s11854-018-0012-4)

## 在一组整数倍中寻找指定数字块

| 文献 | 任意给定块的长度为 $k$，进制为 $b$ | 十进制、$k=1$ | 十进制、$k=2$ |
| --- | --- | ---: | ---: |
| Mahler（1973），定理 1 | $1\le m<b^{2k+1}$ | $m\le999$ | $m\le99\,999$ |
| Berend–Boshernitzan（1994），定理 1.1 | $1\le m<2b^{k+1}$ | $m\le199$ | $m\le1\,999$ |
| Bugeaud（2012），定理 8.11 | $1\le m\le b^{k+1}+b^k-1$ | $m\le109$ | $m\le1\,099$ |

- **Kurt Mahler（1973）。** *Arithmetical properties of the digits of the multiples of an irrational number*, *Bulletin of the Australian Mathematical Society* 8，191–203。定理 1 用于预先指定的一个块。定理 2 另给一个倍数，使全部长度为 $k$ 的块都出现无穷次，倍数可随 $k$ 变化。文首第 191 页给出其十进制表述。[期刊 DOI](https://doi.org/10.1017/S000497270004243X) · [Mahler 著作档案的扫描](https://carmamaths.org/resources/mahler/docs/185.pdf)
- **Daniel Berend、Michael D. Boshernitzan（1994）。** *On a result of Mahler on the decimal expansions of (nα)*，*Acta Arithmetica* 66，315–322。第 316 页定理 1.1 给上表第二行。第 318–320 页命题 3.1、定理 3.1 和 3.2 用相距越来越远的数字块及进制的素因子构造反例。例 3.1 给最坏块的界 $M(10,k)\ge8(10^k-1)$，构造中选的是 $k$ 个连续的 9。故它对最坏一位、两位块分别给出 72、792 的下界；这两个数没有约束固定块 7、77 的最优倍数必须如此大。[期刊 DOI](https://doi.org/10.4064/aa-66-4-315-322)
- **Yann Bugeaud（2012，专著）。** *Distribution Modulo One and Diophantine Approximation*，第 8 章，170–194 页。第 186 页定理 8.11 和定义 8.12 给出上表第三行及原文采用的最坏块定义。引用比较时要记录块是否预先指定，以及倍数可否随块改变。[第 8 章 DOI](https://doi.org/10.1017/CBO9781139017732.010) · [可检索的书稿，第 186 页](https://staff.dc.uba.ar/becher/aa/Bugeaud2012.pdf#page=204)
- **N. K. Meher、K. Senthil Kumar、R. Thangadurai（2017）。** *On a theorem of Mahler*，*Proceedings of the American Mathematical Society* 145，4607–4615。第 4608 页定理 1 从一个零串后接非零数字的正频率，推出某个倍数内目标块的定量出现结果。应用到 √2 时需要先验证零串频率的前提。[期刊 DOI](https://doi.org/10.1090/proc/13616)
- **Aparna Tripathi（2025）。** *A note on Mahler’s theorem*，*The Mathematics Student* 94 (1–2)，194–199。第 195 页定理 1.1 从输入数字块 $0a$ 和参数不等式给出一段倍数，保证指定位置变成目标数字。该不等式在 $b=10,b_0=7$ 时没有可行的 $a$。可以对照这种局部推断与本项目的窗口检验。[印度数学会原刊](https://www.indianmathsoc.org/pdf/Mathstudent-V94-part1-2-2025.pdf)
- **Bryna Kra、Scott Schmieding（2026 年 11 月 3 日，预印本 v1）。** *IC-rigidity and generalizations of a theorem of Mahler*，arXiv:2611.05607。第 1 页定理 1.1 表明，对任意无理数 $x$ 和固定正整数 $r$，使全部数字都无穷出现的 $n^r x$ 所对应的倍数，在 $r$ 次幂的乘法半群中为乘法意义下的 syndetic 集。特别地，平方倍也有无穷多组可行。定理讨论的是倍数集的分布。[arXiv](https://arxiv.org/abs/2611.05607)

## 控制长数字段与例外位数

- **D. Ridout（1957）。** *Rational approximations to algebraic numbers*, *Mathematika* 4，125–131。一个推论是，对实代数无理数 $x$、固定有限素数集 $S$ 和 $\varepsilon>0$，分母只含 $S$ 中素因子的既约分数 $p/q$ 只有有限多个满足 $|x-p/q|<q^{-1-\varepsilon}$。把第 $t$ 位之后的一段恒位延长为无限恒位，所得分母整除 $9\cdot10^t$，于是从该处开始的恒位段长度为 $o(t)$。这个推论适用于本项目的剩余窗口图。[期刊 DOI](https://doi.org/10.1112/S0025579300001182) · [Bugeaud 对受限分母版本的陈述，第 2 节](https://jtnb.centre-mersenne.org/item/10.5802/jtnb.749.pdf)
- **D. Ridout（1958）。** *The p-adic generalization of the Thue–Siegel–Roth theorem*，*Mathematika* 5，40–48。取有限位 $2,5$ 后的分母界给出了同一块内两个 Pell 范数的最大公因数估计及四点交比的非有理性。[期刊原文](https://doi.org/10.1112/S0025579300001339) · [本项目的线性化](local-norm-lcm.md)
- **Yann Bugeaud、Jan-Hendrik Evertse（2008）。** *On two notions of complexity of algebraic numbers*，*Acta Arithmetica* 133，221–250。定理 3.1（刊页 225，预印本第 4 页）说明，固定代数无理数和进制后，前 $N$ 位相邻数字变化次数至少为常数乘 $(\log N)^{3/2}/\sqrt{\log\log N}$，对充分大的 $N$ 成立。这给变化位置计数；指定数字 7 的出现次数是另一个统计量。另用定理 5.1 分别给出每个带符号平方类的一致晚期次数界，以及单个素数提供固定范数对数份额的全程次数界。[平方类的代入](local-norm-primes.md) · [素数幂的代入](local-norm-dominant-primes.md) · [期刊 DOI](https://doi.org/10.4064/aa133-3-3)
- **David H. Bailey、Jonathan M. Borwein、Richard E. Crandall、Carl Pomerance（2004）。** *On the binary expansions of algebraic numbers*，*Journal de Théorie des Nombres de Bordeaux* 16，487–518。定理 7.1 证明二进制中 1 的计数有 $N^{1/d}$ 阶下界，$d$ 为代数次数。Boris Adamczewski 与 Colin Faverjon 的 2012 年论文第 2 页定理 1 将带有效阈值的非零位数量下界写成任意整数进制的形式。Bugeaud 专著第 176 页定理 8.5 亦给出显式界。这些结论计普通数字的非零位；比较一个有理模板产生的逐位差可以有负号，应用非零位定理前须处理借位。[BBCP 期刊 DOI](https://doi.org/10.5802/jtnb.457) · [Adamczewski–Faverjon 期刊 DOI](https://doi.org/10.1016/j.crma.2011.12.002)
- **Hajime Kaneko（2012）。** *On the number of digit changes in base-b expansions of algebraic numbers*, *Uniform Distribution Theory* 7 (2)，141–168。定理 2.1 用对称带符号的数字展开，结合最小多项式的整除条件，证明某些代数数的相邻数字变化次数达到 $N^{1/d}$ 阶。证明借助一个具有非平凡周期的有理数。定理对首一的 $X^2-2$ 不能直接代入，因为其辅助整数必须整除首项系数且不能整除另一个整数。对带有非终止展开的固定有理模板，经过仿射变换，Kaneko 的定理还可推出逐位距离的增长阶，见[模板距离证明末节](periodic-distance.md)。与“同有理数前 $N$ 位相异多少次”相关的是这种证明机制。[作者稿](https://www.math.tsukuba.ac.jp/~kanekoha/b-aryexpansion%28revised%29.pdf)

## 固定块最优常数的查新范围

此次核对了 Mahler、Berend–Boshernitzan、Bugeaud 第 8.6 节及后续的条件频率和动力系统推广，并以指定块、最小倍数、十进制数字 7／77、35／493 组合检索。上述资料中没有定位到精确给出这两组数值的定理。Berend–Boshernitzan 第 3 节的稀疏位下界构造是已有的直接先例。项目中的固定块最优值以项目自身的上下界证明为据，其发表优先性仍未确认。

[对所有指定词的统一下界](uniform-lower.md)是项目内给出证明的估计。它与文献中对最坏目标词的线性下界具有不同量词。对这一逐词估计及其精确常数，尚未完成系统的发表优先性核查。

## 34 倍例外尾部的进一步约束

- Bugeaud 与 Dubickas，*Fractional parts of powers and Sturmian words*（2005），定理 2.1。对代数无理数十倍轨道的闭区间宽度限制可用于 0 和不相邻 1 构成的归一化尾部。[原论文](https://www.numdam.org/item/CRMATH_2005__341_2_69_0.pdf) · [项目推导](orbit-width34.md)
- Vandehey 的 *On the binary digits of $\sqrt 2$*（2018）证明 $\liminf A(N)^2/N\ge2$，其中 $A(N)$ 计前 $N$ 个二进制小数位中的 1。他在 2021 年报告第 11 页将 $2.119$ 标作未发表并加问号。Dubickas（2019）的 $8/\pi$ 对应 $\limsup A(N)^2/N$。这里的上、下极限决定结论能用于哪些前缀。[Vandehey 正式论文](https://math.colgate.edu/~integers/s30/s30.pdf) · [2021 年报告，第 11 页](https://www.irif.fr/~numeration/uploads/Main/vandehey_2010518.pdf#page=11) · [Dubickas 原文](https://doi.org/10.2298/AADM180720014D)
- Gang Yu 研究有限二阶加法基时使用了和、差分布及奇偶频率之间的 Fourier 比较。项目用平方进位在所有区间给出的带误差质量下界作输入，分别用分段线性函数和三角多项式取得显式常数。已核对的数位文献支持以上数值比较，数值界的发表优先权尚待核实。[Yu 的分段权函数方法](https://doi.org/10.1090/S0002-9939-08-09430-6) · [Yu 的 Fourier 估计](https://doi.org/10.1016/j.jnt.2015.04.007) · [项目的有限前缀证明](binary-sqrt2-fourier-liminf.md)
- Gorodetsky，*Sums of two squares are strongly biased towards quadratic residues*（2023）。引言陈述 Landau 对可写为两平方和的整数的计数渐近式，本项目仅用其自然密度为零的推论。[期刊论文](https://msp.org/ant/2023/17-3/ant-v17-n3-p06-p.pdf) · [平方位置推论](sumset34.md)
- Kevin Ford, *The distribution of integers with a divisor in a given interval*（2008），推论 3 给出具体定量乘法表界；二次位置像的两首项符号相反且判别式分裂时，完成平方将计数化到此处。[Ford 原论文](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=7) · [位置模型中的用法](quadratic-position-masks.md)
- Kenneth S. Williams, *Mertens’ theorem for arithmetic progressions*（1974），用于对模 4 惰性素数的区间筛给出系数统一的估计。[原论文](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf) · [筛权与可移动平移](quadratic-position-masks.md)
- Gilson，*Explicit separation of quadratic irrationals from the middle-third Cantor set*，2026 年 9 月更正版。作者撤回了早期版本关于二次无理数离开三分 Cantor 集的结论，并解释了循环论证。该工作涉及三进制，不能为本项目的十进制尾部提供排除定理。[作者更正说明](https://arxiv.org/abs/2601.11799v3)

## 乘数密度、连分数与闭不变集

- Melvyn B. Nathanson，*Cassels Bases*（2010），定理 6、7。用首尾相接的等差数列构造稀疏的二阶渐近加法基。项目用同一组等差数列的同余性质，要求每个充分大的整数在任意尾集里有至少预先指定次数的无序二项和表示。[作者全文](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf#page=14) · [论文](https://www.theoryofnumbers.com/melnathanson/pdfs/nath2010-138.pdf) · [推导](gap-plateaux.md)
- Boris Adamczewski、Yann Bugeaud，*Dynamics for β-shifts and Diophantine approximation*（2007），第 2 节定理 ABL 陈述整数进制中代数无理数展开的丢番图指数为 1。项目用 Ridout 的分母估计直接控制连续相等的间距能持续的总长度。[作者全文](https://adamczewski.perso.math.cnrs.fr/AB_ETDS.pdf#page=3) · [论文](https://adamczewski.perso.math.cnrs.fr/AB_ETDS.pdf) · [等间距段推导](gap-plateaux.md)
- Paul Erdős，*Problems and Results on Combinatorial Number Theory*（1973），关于无限 Sidon 集密度的讨论提供了多尺度计数短距离的背景。项目中的有限观察长度和重复次数由单独的计数证明给出。[论文扫描](https://users.renyi.hu/~p_erdos/1973-21.pdf#page=13) · [论文](https://users.renyi.hu/~p_erdos/1973-21.pdf) · [数对距离推导](repeated-distances.md)

- Alon 与 Peres，*Uniform dilations*（1992），第 26–27 页，推论 7.2 及随后说明。对每个无理数，使全部数字各自出现无穷次的整数乘数具有自然密度 1。项目用十进制尾数的有理逼近给每个固定数字串的例外乘数建立有限区间计数界。[作者全文](https://web.math.princeton.edu/~nalon/PDFS/Publications2/Uniform%20dilations.pdf) · [项目计数证明](exceptional-multipliers.md)
- Kleinbock 与 Weiss，*Badly approximable vectors on fractals*（2005）。其关于自相似集的定理适用于只含 0 和孤立 2 的集，以及由 200000 和 202000 构成的子集。这给出满足多项禁尾必要条件的坏逼近数。[期刊全文](https://people.brandeis.edu/~kleinboc/Pub/badjournal.pdf) · [与二次性的关系](badly-approximable-tail.md)
- Furstenberg，*Disjointness in ergodic theory, minimal sets, and a problem in Diophantine approximation*（1967）。两个乘法独立的整数在圆周上的联合不变闭集定理，可推出固定底数的幂乘数中也有有界间隔的好指数。[原论文](https://doi.org/10.1007/BF01692494) · [幂乘数的证明](power-multipliers.md)

- Lindenstrauss、Meiri、Peres，*Entropy of convolutions on the circle*（1999），第 875 页定理 1.7。对十倍不变遍历测度，该定理通过自卷积、遍历分解把一类高熵结论推广到一切正熵。项目在任意移动的频段上验证其三个条件，得到任意正幂以下的例外数上界。[期刊原文](https://annals.math.princeton.edu/articles/12470) · [推导](entropy-exceptions.md)
- Shallit，*Simple Continued Fractions for Some Irrational Numbers*（1979），定理 8、9。取底数 10 给出部分商至多 12 的稀疏展开 $\sum_{j\ge0}10^{-2^j}$。它在每个尺度都有区间恰好达到 $9^r$ 个例外，并达到成对例外界中的指数。[作者全文](https://cs.uwaterloo.ca/~shallit/Papers/scf.pdf) · [数位复制证明](doubled-exceptions.md)

## 素数公步长、加法大筛与既约 Pell 范数

- H. L. Montgomery、R. C. Vaughan（1973），*The large sieve*, Mathematika 20，119–134。对模一间距至少为 $1/Q^2$ 的频率给出二次和界。本项目用它比较素数步长与全体滞后的短原始命中密度。[期刊](https://doi.org/10.1112/S0025579300004708) · [作者全文](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf) · [项目证明](prime-stride-primitive.md)
- Kunrui Yu（1999），*p-adic logarithmic forms and group varieties II*, Acta Arithmetica 89，337–378。定理 1、2 给出固定有限位上乘积减一的显式估值上界，本项目用于定位二次域内指定范数的游程起点。[期刊](https://doi.org/10.4064/aa-89-4-337-378) · [单位分解与应用](prime-stride-arithmetic.md)
- Carlo Sanna（2016），*The p-adic valuation of Lucas sequences*, The Fibonacci Quarterly 54，118–124。实际所用 Pell 序列在 2 和 5 的估值也在笔记中给出了直接递推证明。[原论文](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf) · [直接证明](prime-stride-arithmetic.md)

- Wassily Hoeffding（1963），*Probability inequalities for sums of bounded random variables*，以及 Franz Mertens（1874）的素数乘积估计。在完全既约的孤立命中构造中，前者保证一个有限词同时适用于所有候选滞后，后者给出逐个 $t$ 的互素率下界。组内平均的互素率也有笔记中的直接证明。[Hoeffding 原论文](https://doi.org/10.1080/01621459.1963.10500830) · [Mertens 原论文](https://doi.org/10.1515/crll.1874.78.46) · [构造](prime-stride-isolated.md)

## 局部 Pell 范数的乘积与时间图

- Kővári、Sós、Turán，*On a problem of K. Zarankiewicz*，1954。局部时间图的四环计数沿用度数及共同邻居的双重计数。[原论文](https://doi.org/10.4064/cm-3-1-50-57) · [时间图推导](local-norm-isolated.md)
- Liu、Pach，*The number of multiplicative Sidon sets of integers*，2018 年预印本。乘法 Sidon 性质与因子二部图中四环的对应可用于估计两个短因子表所覆盖的行。[作者预印本](https://arxiv.org/abs/1808.06182) · [范数乘积推导](local-norm-determinants.md)


### 十进制幂横坐标与整数曲线分支

- Y. Bilu、A. Borichev，*Remarks on Eisenstein*，定理 6.1 控制代数幂级数系数的各处绝对值，用于在无穷远将整数坐标分支截断为多项式并统一估计尾项。[论文](https://arxiv.org/abs/1112.2290) · [本项目应用](prime-window-algebraic-curves.md)
- P. Corvaja、U. Zannier，*Some new applications of the Subspace Theorem*；A. Scremin，*Diophantine inequalities with power sums*。两文中的幂代入、Puiseux 方法及有限例外与本项目的一致点数结论的比较见曲线笔记。[Corvaja–Zannier](https://doi.org/10.1023/A:1015594913393) · [Scremin](https://www.numdam.org/articles/10.5802/jtnb.601/)

## 相邻输入的数字相关与相邻范数

Morgenbesser–Spiegelhofer 研究固定整数平移下的数位和相关，Spiegelhofer–Wallner 给出二进制加固定整数后数位和之差的分布估计。本项目对实数小数的各数字总次数做二阶平均，目标是反推被平移量的十进制访问频率。素数转移使用 Montgomery–Vaughan 的素数指数和估计。各结论的发表优先性仍需进一步核对。[数位和相关原文](https://dmg.tuwien.ac.at/spiegelhofer/files/2012_Morgenbesser_Spiegelhofer.pdf) · [二进制加法的分布](https://arxiv.org/abs/2005.07167) · [素数指数和，第 17.2 节](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf) · [直方图反演](digit-histogram-covariance.md)

相邻范数中，用 Ridout 的受限分母逼近界分离公因数的两个指数范围。给出一族固定素数时，用 Chebotarev 的共轭类密度计算。显式的模 73、137 检验另有有限域计算。[Ridout 原文](https://doi.org/10.1112/S0025579300001182) · [Stevenhagen–Lenstra 对 Chebotarev 定理的阐述](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/cheb.pdf) · [数位与范数证明](shifted-norm-word-primes.md)


### 多项式词复杂度与和集

- D. W. Masser，*Algebraic independence properties of the Hecke-Mahler series*（1999）。在同一代数点对若干实二次斜率的完全独立性判据能直接排除多路旋转交错。此处使用原论文的同点结果。[期刊 DOI](https://doi.org/10.1093/qjmath/50.198.207) · [定理 7.3 的陈述](https://adamczewski.perso.math.cnrs.fr/RegularSingular2.pdf#page=35) · [应用](polynomial-complexity-and-algebraicity.md)
- Petridis 的 Plünnecke 型集合不等式，与 Lindenstrauss–Meiri–Peres 定理 1.1 的卷积熵增长共同给出十进制词库的倍增判据。[Petridis](https://arxiv.org/abs/1101.3507) · [Lindenstrauss–Meiri–Peres](https://arxiv.org/pdf/math/9905213#page=2) · [判据](word-library-additive-growth.md)
- Gavin Brown，*Inequalities for measures of sum sets*，回顾了三分 Cantor 集中的子集正测度和集定理。与有限十进禁词及乘数区间的版本可对照阅读。[Brown 原文](https://maths.anu.edu.au/files/CMAProcVol15-Brown_1.pdf) · [十进制情形](exceptional-word-sumsets.md)
- L. J. Guibas、A. M. Odlyzko（1981），*String overlaps, pattern matching, and nontransitive games*。自重叠与交叉重叠生成函数用于带异色等待的反射观测。[论文](https://doi.org/10.1016/0097-3165(81)90005-4) · [更新方程](reflected-word-rare-window.md)
- Montgomery 与 Vaughan，*Multiplicative Number Theory II*，§17.2 定理 17.1。对约分分母 $q$ 的实频率逼近给出 $Nq^{-1/2}+N^{4/5}+(Nq)^{1/2}$ 乘对数幂的加权素数指数和界。与 Ridout 的一致分母下界结合，可对真实代数数的移动十幂频率得到素数修正的短弧计数。[作者原文](https://personal.science.psu.edu/rcv4/571s25/montgomery-vaughanII.pdf#page=77) · [素数校正和素数模数](high-sparse-power-offsets.md)

- Henryk Iwaniec，*On the problem of Jacobsthal*（1978），给出由 $r$ 个素数覆盖的最长连续整数段 $O(r^2\log^2(2r))$。对各素数先用中国剩余定理平移禁类，再将该界用于两个连续收敛分母的线性组合，可构造所有素因子都指数大的例外模数。[论文](https://doi.org/10.1515/dema-1978-0121) · [高位修正与坏模数](high-sparse-power-offsets.md)
