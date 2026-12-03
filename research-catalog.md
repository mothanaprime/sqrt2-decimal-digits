# 专题原文总目录

本页收录项目根目录的全部 525 篇专题 Markdown，分为 30 组。每篇仅列一次，链接文字采用原文件的首个一级标题。沿下列问题可找到具体证明、条件归约、反例或有限计算。

先读[研究总览](OVERVIEW.zh.md)了解各条路线已经证明到哪一步。研究总览、方向表、文献索引另作入口；Lean 模块、脚本与数据由相应专题链接。

[原数与整数倍](#digits) · [词熵与复杂度](#complexity) · [单次回返与临界窗口](#returns) · [短弧与素数步长](#short-arcs) · [Pell 单位与范数](#norms)

<a id="digits"></a>

## 原数的数字、整数倍与例外（308 篇）

### 原数反复出现哪些数字和词（136 篇）

先确认原问题的量词，再看两数字尾部在词种数、重复次数与有向切换上会受到哪些限制。

- [单个代数无理数的十进制是否包含一切有限字串？](algebraic-disjunctivity.md)
- [正向大值的逐前缀不等式，正峰稀少时真实 7 至少占八分之一](carry-positive-average.md)
- [每个充分长前缀要么有正比例的正峰，要么至少 12.5075% 的位置写 7](carry-positive-density-cap.md)
- [每个充分长前缀，正峰至少占一亿分之一或 7 超过 13.6%](carry-positive-laplace.md)
- [若 7 有限，同一列达到 68475200 的正峰在任意移动长窗中占比严格超过 1/11](carry-reset-window-floor.md)
- [单列模 9 保留有限支的全部词复杂度，模 7200 无条件不是三自动](carry-reset-nine.md)
- [稀疏的 7 若没有带来几乎处处的正峰，有符号位置和必须有线性大的频率](carry-sparse-peak-spectrum.md)
- [单条修正平方进位的晚窗，无条件恢复从首位起的全部有符号 7 位置](carry-reset-late-decoding.md)
- [一阶平均有界而 7 无限时，有符号位置列必须在许多频率上有能量](carry-first-mean-spectrum.md)
- [一阶平均的剩余分支要求共同的绝对连续谱和线性多个大奇异值](carry-endpoint-spectrum.md)
- [十进重置的晚窗能读出多少历史，均方根至少记住多少枚 7](carry-reset-history.md)
- [单对镜像平方进位的计数误差，以及由已见两半分别给出的晚振幅门槛](carry-mirror-discrepancy.md)
- [每个幂次晚窗都有分散的 4257 尖峰，并且有更高尖峰或真实 7 的倍增链](carry-doubling-chains.md)
- [二次无理数的数位变化下界提高到对数的 9/4 次方除以二重对数平方](endpoint-square-log-bound.md)
- [任意分段选周期时，二次无理数的真实晚窗仍需许多段](endpoint-separated-switches.md)
- [端点切换稀少时，许多真实跳点必须成对靠近](endpoint-close-pairs.md)
- [截断平方中可以相消的各组如何限制原数位置的群标签](endpoint-square-labels.md)
- [单条平方二阶差很少达到 19602 时，最后的两类命中必须满足什么比例？](carry-plateau-resonance.md)
- [普通平方进位的有限组二阶差能控制真实区间命中数](carry-no-cancellation.md)
- [二阶进位差的奇偶精确定位与小模数预测误差](carry-small-moduli.md)
- [多允许一个百进块值后，平方二阶差与真实 7 的精确计数](carry-redundant-seven.md)
- [两条平方进位差定位真实 7，模 97 的一组三行还可逐块解码](carry-interval-packing.md)
- [纯 Pell 余数的极限测度、正规性与真实 7](pell-direction-seven.md)
- [真实 Pell 模逆余数单列满维，隔两行的联合维数检测缺字](pell-residue-information.md)
- [三列 Pell 余数的联合极限，任意两列趋均匀，第三列精确保留真数字](pell-three-column-resonance.md)
- [Pell 共振只查前九个谐波，首八个全零仍可缺 7](pell-nine-harmonics.md)
- [缺 7 的九谐波门槛夹在 0.0358636 与 0.035865029 之间](pell-harmonic-threshold.md)
- [同一真实位置的两列 Pell 模逆，错开后均匀，对齐时检验 7](pell-reciprocal-collision.md)
- [真实 7 计数与一组模 5 Hurwitz ζ 和的有界误差公式](seven-hurwitz-sum.md)
- [若最终缺 7，两张余数表不能同时只有线性词数](mixed-residue-word-growth.md)
- [缺 7 会迫使两种下标进制的联合预测出错](mixed-base-seven-rectangles.md)
- [把 7 分别并入 6 和 8 后，首一二次式能否持续存在？](folded-quadratic-test.md)
- [两路改写的二次根检验，临界长度与每 18 个起点的覆盖](folded-root-columns.md)
- [比较真实整数平方进位的大小，单处倒序与去掉直线后的二阶差](carry-order-seven.md)
- [正峰比例与 7 比例的联合下界](carry-peak-tradeoff.md)
- [若 7 有限，同一列的六千六百万正峰在任意长窗中的比例严格超过 1/11](carry-peak-floor-fft.md)
- [有限 7 时的正峰、整数总数和真实数位的条件熵](carry-reset-innovation.md)
- [两条重置平方进位各有自然边界，每个前缀的有理递推阶至少为对数平方除以双对数](carry-reset-rational-rank.md)
- [单列模 51 或镜像模 41 可逐项读回，任意素数进制都有非自动余数列](carry-prime-read.md)
- [删去早期固定比例后，晚窗均方根仍控制 7 的次数](carry-annular-energy.md)
- [每个幂次晚窗都有对数多个大振幅，有限 7 时还能指定正号](carry-reset-late-peaks.md)
- [一阶平均有界时，孤立的线性尖峰迫使 7 的窗计数波动](carry-peak-partners.md)
- [平移百进块偏离常数时，严格平方对要写出多少个内部数字？](carry-signed-pair-digits.md)
- [单列真实平方进位若贴近直线，偏离块的两种有符号和值都必须铺开](carry-affine-square-rigidity.md)
- [用径向积分改进镜像计数误差的一个中间步骤](carry-radial-discrepancy.md)
- [一对镜像平方进位就能排除正密度抵消](carry-mirror-energy.md)
- [只读有限前缀，十进双列的均方根控制真实 7 次数](carry-mirror-prefix.md)
- [两相位二阶差有界时，混合和受限与例外位置成基可以并存](carry-sparse-mixed-example.md)
- [单条平方差的单侧分类，以及两相位同时有界时的八边形](carry-half-balance.md)
- [纯端点尾的变位位置和必须反复具有至少十种严格表示](endpoint-repeated-switch-sums.md)
- [两个相位各有四个可认证的内根，7 比 5 时每枚晚尖峰至少有四个近邻](carry-filter-roots.md)
- [若两相位只有有限跨界，原来的两条二阶差在每个比例晚窗都反复达到 98010](carry-two-phase-diameter.md)
- [二次无理数的数位反复违反每条短递推，且违反位置彼此远离](quadratic-moving-period-distance.md)
- [单条二阶差的尖峰在每个模数下必须铺开](carry-spike-arcs.md)
- [两条整数进位差若线性相关，无限跨界就不能有比例空档](carry-rational-rank-gaps.md)
- [一条整数二阶差足以恢复原数，两种相位都有反复的大值](carry-amplitude-decoding.md)
- [单条二阶差的倍下标检验，稀疏增长与两个固定振幅门槛](carry-abel-spikes.md)
- [只保留二阶差尖峰仍能还原原数，负实半径还约束块的奇偶偏差](carry-spike-reconstruction.md)
- [大振幅只占零密度时，候选原数集合的维数为零](carry-spike-size.md)
- [若跨界最终停止，任意晚比例窗的两条整数进位差都记得完整跨界史](carry-terminal-rank.md)
- [最终缺 7 会迫使十条相邻平方进位同步达到线性递推阶](carry-shift-linear-rank.md)
- [真实分支若永久传递，九组平方进位差只能留下一个独立方向](carry-joint-difference-rank.md)
- [若平方进位模 97 自动，原数的 7 必有界间隔出现](carry-missing-digit.md)
- [平方进位的多平移排除、全大块超越与完整根表中断](carry-shift-separation.md)
- [固定把 7 改成 6，完整根表的非真分支与统一词熵上界](folded-false-branches.md)
- [一条预定改写流的根编号传递与无穷次检验](single-root-schedule.md)
- [三倍窗持续有首一式时，每个前缀只有常数种倍长延拓](folded-switch-count.md)
- [三倍窗的全部有限候选可以用多项式时间列举](folded-switch-enumeration.md)
- [去掉近整数限制后，三倍窗的前缀数与四种维数](unguarded-fold-spectrum.md)
- [永远缺 7 的展开也满足真尾乘积下界和增长次数的卷积界](missing-digit-tail-bounds.md)
- [不读原行的二次非对角和逐位识别 7](quadratic-off-diagonal.md)
- [四条辅助数列的三重非对角和能检出每个晚 7 或其后两位的 7](cubic-off-diagonal.md)
- [用非对角九重卷积和稀疏旋转弧判定数字 7](off-diagonal-seven.md)
- [把逐位余数代回真实取值点，全部代数素数的预算与指定数字 7](digit-mask-mahler-field.md)
- [两种余数序列若都自动，2 和 7 的位置值代数独立](independent-digit-pairs.md)
- [把 7 改为 6 后，两个相邻的首一二次检验](single-folded-monic.md)
- [用两张余数表检测 7，并控制不同跨度的递推](digit-filter-bridge.md)
- [把每个 7 改成同一个数，多少次改写能降低卷积关系的最小次数？](digit-recode-pade.md)
- [用前 n 位的平方余数预测随后 n 位中 7 的位置](doubled-prefix-rational-orbit.md)
- [截断倒数在第 3n 位由跟随转为分离](reciprocal-word-transition.md)
- [邻近截断分母各读一盏 7 灯，可以恢复平方根的线性长词](newton-neighbor-bit.md)
- [真实截断分子的乘法阶超过任意线性界](prefix-superlinear-order.md)
- [真实截断分子的乘法阶在典型尺度上至少为 n log log n 量级](typical-prefix-order.md)
- [典型尺度上截断倒数与原数的长词分离](typical-reciprocal-separation.md)
- [真实小数尾排斥可变次数的代数逼近](variable-degree-tail-windows.md)
- [真实尾部的乘积小值界与复制长词的最小代数高度](sharp-tail-polynomial.md)
- [多段真实数位的矩形满秩与最短共同递推](joint-digit-hankel.md)
- [多段递推在任意短区间改位和稀疏有理扰动下保持主项](robust-joint-hankel.md)
- [代数无理数的真实数位具有渐近半长的有理线性复杂度](digit-hankel-rank.md)
- [平方根真实尾部的多项式关系达到渐近维数界](sharp-tail-pade.md)
- [真实小数尾的多项式关系，短窗接近维数上界](tail-pade-amplification.md)
- [任取对数个真实词，删掉多段数字后仍线性独立](sparse-window-rank.md)
- [根号 2 的后一段十进制数位怎样限制前缀？](doubled-prefix-backward-sieve.md)
- [从已读整数向前筛选无 7 词的分支](beatty-prefix-branching.md)
- [一个整数倍能同时给几个代数数安排怎样的小数词？](joint-beatty-words.md)
- [连续从后块读回数字，能把候选数限制到哪里？](overlapping-digit-readback.md)
- [逐行平方检验如何识别高复杂度的代数候选？](readback-algebraic-candidates.md)
- [稀疏改动一个小数后，有多少行还能读回原位？](readback-sparse-resampling.md)
- [稀疏改位后，连续几行会怎样通过读回检验？](readback-resampling-patterns.md)
- [偶尔几乎全通过的候选有多大，每个漏掉的 7 离失败行多远？](readback-failure-locations.md)
- [重叠的平方条件给无 7 续词留下多少选择？](one-sided-overlapping-square-sieve.md)
- [一个前缀中可以同时多次出现多少种词](weak-digit-arithmetic.md)
- [一次有理平移回返能强迫哪些数字集合](rational-phase-alphabets.md)
- [圆周平移后，前 \(L\) 位至少有几位不同？](decimal-translation-hamming.md)
- [平移一个小数，前缀最少要有多少位不同？](decimal-translation-hamming-law.md)
- [两个小数都避开 7，仍能达到平移迫使的最少失配吗？](hamming-without-seven.md)
- [九个实际十进制移位如何检验全部十个数字](word-nine-shift-certificates.md)
- [变动分母的九相位检验与十幂分母的单行判据](nine-phase-moving-denominators.md)
- [九个等距相位避开同一数字的临界误差](nine-phase-geometric-radius.md)
- [八个九分之一平移可以同时避开 7 多久](eight-phase-avoidance.md)
- [部分九分之一平移能认证多少个带有数字 7 的晚窗口](word-partial-phase-counts.md)
- [9x 的哪些输入词必使 x 在同一段出现 7](word-forcing-seven-library.md)
- [从 9x 的一个短词强迫 x 的全部十个数字](word-forcing-all-digits.md)
- [任意进制中能强迫商的全部数字的最短输入词](base-all-digit-trigger.md)
- [九个平移都有许多 7，能否保证某个固定强迫词反复出现？](trigger-recurrence.md)
- [每个长区间里有多少种反复出现的短词](local-dictionary-windows.md)
- [根号 2 数位中的指定有向词与两数字尾部](weak-digit-dynamics.md)
- [如果根号 2 的尾部只写 0 和 9，两种数字怎样换位？](endpoint-frobenius-phases.md)
- [只写 0 和 9 时，变位能否集中在偶数位置？](endpoint-parity-annuli.md)
- [端点数位很少改变时，三倍与十一倍下标的余数怎样共同分布？](endpoint-ray-profiles.md)
- [单个端点词可以同时满足多高精度的三进状态递推？](endpoint-lifted-state-model.md)
- [在成倍增长的位置上，0、9 至少能组成多少种词？](endpoint-dilated-words.md)
- [有库外数字时，成倍下标上的真实 0、9 词](endpoint-phase-defects.md)
- [在不同幂次的下标上，真实的 0 和 9 会怎样共同出现？](endpoint-power-sampling.md)
- [在几乎同一幂次的下标上读根号 2，端点词的频率怎样变化？](endpoint-nearby-sampling.md)
- [临界两位取样的最佳常数与接近等号的轮廓](endpoint-critical-smoothing.md)
- [在同一个整数区间反复平方取样，能读到全部 0、9 词吗？](endpoint-folded-sampling.md)
- [在同一个比例窗口内，用整数平方根读出全部端点词](endpoint-integer-root-tree.md)
- [在靠近 \(B\) 和 \(3B\) 的两段位置读出所有端点词](endpoint-paired-index-sampling.md)
- [在根号 2 的成倍下标上，模 3 和模 11 能同时读出多少种词？](endpoint-joint-words.md)
- [三组素数余数能同时组成多少种词？](endpoint-three-prime-profiles.md)
- [模 11 的四种端点状态至少需要多少次变位？](endpoint-switch-cycle.md)
- [所有固定模数的端点反号递推能强迫哪种有向变位？](endpoint-directed-switch-model.md)
- [两种数字的窗口与 7/3 次幂](weak-digit-literature.md)
- [假设根号 2 几乎只写 1、4，三位词和隔位切换有多少](weak-binary-blocks.md)
- [四位词的第五名与两个周期共存](weak-binary-longwords.md)

### 二元尾部的同色位置和（44 篇）

这些笔记从进位和多重加法约束假想的二元尾部。按指定数字对、和的重数、不同和值与 Fourier 分析逐步细化。

- [代数次数、进制与同色位置的多重和](algebraic-digit-sums.md)
- [任意次数代数无理数的非零位可以集中在多短的区间里？](algebraic-digit-interval-covers.md)
- [一个非零数位下界能同时用于所有整数进制吗？](uniform-base-nonzero-digits.md)
- [代数数的非零数位位置和需要多少种不同表示？](algebraic-digit-sum-multiplicities.md)
- [平方位置以外，根号 2 的数位还须有多少处偏离给定的周期词？](quadratic-position-masks.md)
- [二次位置内允许任意填字时，平方读回要失败多少次？](quadratic-mask-readback.md)
- [两个分别截断的整值二次多项式像，有多少个不同和值？](quadratic-image-sumset-uniform.md)
- [截断平方差的不同和值与乘法表](signed-quadratic-window-products.md)
- [代数次数、阶乘整除性与数位位置的极限测度](algebraic-digit-convolution-limits.md)
- [任意次数的自卷积支配均匀区间，至少需要多少总质量？](power-convolution-fourier-gap.md)
- [根号 2 的中段前缀与一般数位和的上下极限](digit-prefix-limits-tradeoff.md)
- [平方根在二进制位置和中有多少重复表示？](critical-prefix-sum-collisions.md)
- [十进制平方根的临界数位和与数字 1、2](even-base-small-digit-premium.md)
- [数位 1 和 3 同时很少时，平方根的十进制数位和至少有多大？](decimal-low-odd-carry.md)
- [从九补数的平方进位给十进制根号 2 的数字 7 计数](decimal-digit-seven-carry-potential.md)
- [从平方的正进位直接计数十进制数字 7](decimal-seven-positive-carry.md)
- [从连续九个平方进位读出背景数字 8 附近的 7](interior-background-carry-phases.md)
- [以 6 为背景，用带符号的小数位计数 7](centered-six-digit-phase.md)
- [预先指定任意十进制词，哪一个相邻词能用于计数？](word-pair-carry-orbits.md)
- [代数数的数位和接近 Gamma 上极限时，各段怎样分配质量？](critical-digit-profile-stability.md)
- [平方根数位的频率偏差能把上极限提高多少？](critical-square-root-spectrum.md)
- [单侧卷积在原点需要多少临界可积性？](one-sided-convolution-lorentz.md)
- [单侧二重卷积可以用少于 $2/\sqrt\pi$ 的质量覆盖](one-sided-riesz-perturbation.md)
- [单侧二重卷积的阶梯模型与五分之四的覆盖效率](one-sided-step-convolution.md)
- [每个长二进制前缀里，平方根至少有多少个 1？](binary-square-root-convolution.md)
- [一个 18 次 Fourier 权函数给出的平方根数位下界](binary-fourier-convolution-weight.md)
- [二进制根号 2 的前 N 位至少含有多少个 1？](binary-sqrt2-fourier-liminf.md)
- [根号 2 的前缀下界在哪些长度需要减去常数？](sqrt2-prefix-exceptions.md)
- [根号 2 的十进补数字：零进位强迫多长的和集空档？](decimal-complement-zero-carries.md)
- [代数方程的一个卷积系数可以从相邻系数恢复吗？](square-coefficient-erasure.md)
- [真平方系数的高阶差分能否一直很小？](square-coefficient-finite-differences.md)
- [滑窗内能选出多少个互不共用位置的长数对？](long-span-distinct-positions.md)
- [每个和值有很多种表示时，能保证多少个长跨度和值？](long-span-sumset-models.md)
- [保留远距离和值的极端尺度，还能通过受限分母逼近检验吗？](long-span-ridout-overlay.md)
- [原数里的八种数字与九重位置和](weak-binary-sumset.md)
- [21 对预定数字的八元外位与九重位置和](weak-sumset-alphabets.md)
- [全部 45 个十进制数字对的十重位置和](weak-sumset-endpoints.md)
- [两个数字共享同一个十重位置和](weak-common-sum-centres.md)
- [只写 1、4 的尾部能通过多长的平方相位检验？](binary-tail-phase-tests.md)
- [复制真实平方根尾部需要多高的二次无理数](specific-square-targets.md)
- [晚窗口中的两色共同位置和](weak-common-sum-windows.md)
- [十重位置和的平方和下界](weak-tenfold-energy.md)
- [十重位置和的个数与尺度分布](weak-tenfold-spread.md)
- [二元尾部的同色位置有无穷多个十重和](weak-tenfold-fourier.md)

### 整数倍中指定词的阈值与出现位置（85 篇）

从单个 7 和 77 进入任意进制的有限词，再看最晚命中位置及移动观察窗。

- [一个 7 的精确倍数阈值](single-seven.md)
- [十个十进制数字各自需要多少个整数倍？](digit-table.md)
- [连续两个 7 的最优倍数为 493](double-seven.md)
- [任意进制、任意有限词的整数倍临界值](general-blocks.md)
- [每个高位十幂加一个非零十进位，能给两个根号指定哪些数字？](sparse-power-correction-pool.md)
- [同一个稀疏十进乘数能在多处指定小数词吗？](sparse-multiplier-windows.md)
- [稀疏修正后的两个长词何时能够重合？](sparse-offset-word-spacing.md)
- [根号 2 的哪个正整数倍最先以指定长度的 7 串开头？](first-seven-multiplier.md)
- [从 $11x$ 的七位短词读出原数中的 7](short-eleven-forcing.md)
- [两个十幂的下标都可移动时，一次命中能在原数中读到什么](moving-lag-reflection.md)
- [在全部两位周期目标中，找出能以最少精度逼出 7 的一个](two-digit-phase-optimization.md)
- [全部两位周期中，哪一个最能迫使原数出现 7？](odd-lag-phase-competitors.md)
- [奇数滞后时，重复 75 的精确左右边界](odd-lag-phase75.md)
- [两位周期 89 和 98 能在根号 2 的哪一段逼出 7？](odd-lag-89-98.md)
- [规定乘数的十进尾零数后，首个长齐字的精确常数](divisible-first-digit-multipliers.md)
- [最先命中全 7 词的乘数能削去多少个末零？](first-seven-decimal-divisibility.md)
- [最小乘数的末四个零之前能出现哪些词？](first-seven-prescribed-suffix.md)
- [接近首击尺度时，乘数的周期片段必须怎样分布？](near-critical-multiplier-periods.md)
- [有限数位规则的乘法像，最大空弧如何随十幂间距变化？](regular-language-dilation-gaps.md)
- [任意目标前缀的四块和五块精确覆盖](uniform-moving-target-blocks.md)
- [对任意实数目标，两个十幂下标的避 7 模型可逼近到六个大位](six-block-coverage.md)
- [任意七块目标都可由一个避 7 数的两幂和逼近](seven-block-moving-target.md)
- [全圆最大空弧的阶恰为八块](eight-block-uniform-gap.md)
- [任意实目标的八块覆盖与全圆最大空弧的主指数](carry-chain-eight-blocks.md)
- [九行加法中，排除任一指定数字需要多宽的窗口？](nine-row-all-missing-digits.md)
- [达到八块精度的检测相位需要多大的周期或分母？](rational-lag-target-height.md)
- [同一个自动数可以检测所有间距中的十进制词](automatic-uniform-lag-target.md)
- [同一检测目标可覆盖全部大间距，其集合的维数](fixed-phase-uniform-detector.md)
- [同一个十进制相位能在所有间距检测十个数字](dyadic-universal-lag-target.md)
- [真实两尾逼近有理目标的例外尺度](lag-ridout-annuli.md)
- [任意指定的 k 位词，两条尾数的和至少要读多远？](forbidden-word-lag-scale.md)
- [用循环窗口的精确递推改进避词块数](cyclic-forbidden-window-bound.md)
- [一次两尾之和命中可强迫所有长度为 k 的词](two-scale-block-word-forcing.md)
- [两条真实十幂尾和何时可以同时回到目标？](odd-lag-joint-return.md)
- [从两条十进尾的和读出 7，随机相位需要多少位？](critical-lag-prefix-law.md)
- [八块目标中不能逐位精确读出的比例指数趋零](eight-block-typical-cover.md)
- [哪些八块十进目标能由避 7 输入精确读到？](eight-block-synchronization.md)
- [几乎每个固定目标到两尾之和的距离都具有指数 8](typical-moving-target-distance.md)
- [九行十进加法中，两位总有路，三位可以阻断](nine-row-digit-obstruction.md)
- [从 101 倍数的小数中读出 7，最短需要十六位](unit-hundred-one-forcing.md)
- [101 个平移中有多少个无穷次出现 7？](hundred-one-recurrent-branches.md)
- [十个指定的有理平移中，多少个四位块出现 7？](hundred-one-sparse-branches.md)
- [从 101 倍数的晚起点读 7，词长能否固定？](hundred-one-late-forcing.md)
- [101 个有理平移在典型晚窗口中各能保证多少个 7？](hundred-one-typical-late-windows.md)
- [哪些平移的 7 能确定原数的同一位是 7？](hundred-one-joint-hit-certificates.md)
- [101 个平移中至少 22 行的 7 位置不能由自动机判定](translated-seven-automatic-rank.md)
- [隐去原数一行，另外一百行究竟能读回哪些 7？](hundred-one-full-mask-decoding.md)
- [隐去模 101 的一行，还能否读出该行的 7？](hundred-one-minimal-lookahead.md)
- [只看一个指定词的出现位置，可以恢复原数多少位？](word-mask-reconstruction.md)
- [恢复原数全部 7 的位置，分母 101 的非零平移最少要八行](hidden-seven-observers.md)
- [八行记录改动几列，会改变原数中多少个 7？](eight-observer-edit-distance.md)
- [八行记录离全程无 7 有多远？逐列最优值与共同近似](hidden-seven-distance.md)
- [同一个避 7 候选能在多少个前缀上达到最优？](eight-conflict-rates.md)
- [八行最优候选何时不能兼顾两个前缀](local-prefix-conflict-words.md)
- [给八行再加一行，哪些名单能在没有 0 和 9 时产生冲突？](extra-observer-conflicts.md)
- [纯 7 循环的前缀冲突与最少四行](pure-seven-observers.md)
- [三列重新计费时，哪些 7 能被冲突检测到？](three-column-conflicts.md)
- [每四枚 7 必有一个重开冲突，任意冲突窗都含 7](restart-conflict-packing.md)
- [常数字之间的孤立 7 可以由有限份名单检测](isolated-backgrounds.md)
- [真实 7 的次数与八行最小修改数能同时取什么值？](eight-joint-spectrum.md)
- [7 的频率和八行修改比例同时指定时，原数集合有多大？](eight-joint-dimension.md)
- [每个十进正规数的八行最小改列比例](eight-normal-distance.md)
- [八行报告的词熵与原数中 7 的频率](eight-observer-entropy.md)
- [八条平移的 7 都难预测，原数仍可永远缺 7](eight-observer-random-counterexample.md)
- [同一个词在有理平移间必须换行多少次？](word-hit-label-switches.md)
- [指定词的联合位置表离周期表多远？唯一需要单列的模板](periodic-word-mask-distance.md)
- [代数数的指定词位置与有限自动机至少相差多少次？](automatic-mask-error-count.md)
- [固定一批平移和前缀长度，同时限制所有自动机的预测](automatic-mask-common-scales.md)
- [跨过最后一个不同数字，能辨认指定词的平移有多少？](word-mask-suffix-disagreements.md)
- [十个指定平移在二次多项式给定的位置以外仍有多少个 7？](hundred-one-quadratic-hit-positions.md)
- [让指定的一个平移恰在平方编号处出现 7](hundred-one-square-carrier.md)
- [九行永避 7 时，哪一行可以承担全部命中？](hundred-one-single-carrier-entropy.md)
- [一个周期词最早出现在哪个平方根的正整数倍上？](periodic-target-first-hit.md)
- [多大的乘数仍能迫使两个十进制前缀分开？](critical-multiplier-hamming.md)
- [用线性多个十进位置同时指定两个无理数的首词](sparse-multiplier-joint-words.md)
- [紧邻给定十幂时，偏移的非零数字能放在哪里？](high-sparse-power-offsets.md)
- [稀疏乘数的联合词计数与词复杂度门槛](sparse-power-word-complexity.md)
- [固定整数偏移能否反复产生任意长的 7 串](fixed-offset-seven-runs.md)
- [两个奇数间距十幂之和在何种精度下迫使原数出现 7？](moving-lag-exact-gap.md)
- [二进制禁词的短乘数窗口与单次切换](binary-forbidden-short-windows.md)
- [对每一个指定的串，至少需要多少个倍数？](uniform-lower.md)
- [任意数字块在临界倍数族中的命中位置](general-position.md)
- [35 个倍数中，最晚在哪一位能再次遇到 7？](position-bounds.md)
- [从 Ridout 定理得到更近的共同观察位置](ridout-windows.md)
- [同一批乘数在多晚的十进制窗口能接受检验？](quadratic-exception-windows.md)

### 35 降到 34 所需的尾部结构（28 篇）

假设前 34 个倍数最终都避开 7，追踪 0 和孤立 2 的位置、间距、和集与连分数约束。

- [34 倍例外所需的十倍轨道宽度](orbit-width34.md)
- [假如前 34 个倍数只有有限个 7，尾部的 2 要出现多少次？](sparse34-count.md)
- [假想尾部的 2 能集中在哪些位置余类？](residue-carry.md)
- [假想尾部若接近交替，必须有多少次 00？](zero-pairs34.md)
- [同一距离在多少对 2 的位置之间出现？](repeated-distances.md)
- [假想的 0、2 尾部中，同一相邻间距至少出现十二次](repeated-adjacent-gaps.md)
- [相邻两个 2 的间距必须多频繁地改变？](gap-plateaux.md)
- [间距可以任意长时，代数数需要多少段稀疏周期？](unbounded-gap-ridout-count.md)
- [如果根号 2 的尾部只有孤立的 2，间距需要变换多少次？](bounded-gap-switches.md)
- [从一个 2 到后面第 k 个 2，哪些距离可以经常相同？](sparse-period-marker-gaps.md)
- [每周期的标记数被 3 整除时，如何检出重复的跨度？](marker-span-divisibility.md)
- [任意多个标记的跨度在同一批前缀上都有幂次例外](marker-span-majority-scales.md)
- [一般二次无理数能与单一间距的数位模板多接近？](quadratic-uniform-gap-templates.md)
- [哪些间距占据了根号 2 尾部的多少位？](gap-dictionary-coverage.md)
- [根号 2 的两种八位块至少要更换多少次](block-switch-frobenius.md)
- [前 34 倍的假想反例不能把所有 2 放在有限族平方数位置上](sumset34.md)
- [有界连分数能否排除只有 0 和孤立 2 的小数？](badly-approximable-tail.md)
- [前 34 倍避开 7 时，词复杂度可以任意缓慢地超过线性](slow-complexity-ridout-blocks.md)
- [前 34 个倍数避开 7 时，有理逼近和词复杂度能否识别根号 2？](trigger-roth-low-complexity.md)
- [固定判别式 8 的二次无理数可以保持多久的受限十进制前缀？](quadratic-height-shadows.md)
- [两个非周期十进制模板的最小二次高度](folded-template-minimal-height.md)
- [有多少个倍数能在前 N 位同时模拟 34 倍避开 7？](finite-avoidance-multiplier-count.md)
- [在短于十进制柱倒数的连续乘数窗口里计数](short-window-avoidance-law.md)
- [全部尺度上长 10^N/N^a 的乘数窗口](polynomial-short-window-law.md)
- [一条 Pell 共振直线上的全部倍频怎样同时相消](norm-grouped-short-windows.md)
- [典型十进尺度上的多项式短窗与连续好尺度](pell-resonance-typical-scales.md)
- [Pell 近整分母的带符号数字与短旋转窗口](gap-rotation-resonances.md)
- [34 倍同时避开 7 的最长等待时间](finite-avoidance-gap-data.md)

### 例外乘数的数目、倍率与加法结构（12 篇）

先看连续区间中的例外计数。后续笔记检查哪些聚点、标记或固定倍率能压低例外数，以及达到同阶上界的模型。

- [一段连续乘数里，有多少个倍数最终避开指定词？](exceptional-multipliers.md)
- [十进制轨道的正熵足以使例外乘数少于任意正幂](entropy-exceptions.md)
- [尾数聚点的有理差与例外乘数](additive-cluster-exceptions.md)
- [两个近似有理差的尾数如何压低全部例外乘数](approximate-additive-clusters.md)
- [两种被零隔开的数字给出整个例外集的指数界](two-markers.md)
- [固定间距 2 反复出现时，例外数仍可能达到九的幂量级](cluster202.md)
- [同时出现孤立的 2 和孤立的 202 时，全部例外都少于 \(9^r\) 阶](isolated-clusters.md)
- [哪些乘数与其两倍能同时例外？](doubled-exceptions.md)
- [哪些固定倍率能压低同时例外的数量？](multiplier-ratios.md)
- [例外乘数的固定和表示数与加法能量](exceptional-sum-fibres.md)
- [例外乘数占满词库的一定比例时，和集与差集有多大](exceptional-word-sumsets.md)
- [哪些丢番图逼近性质仍允许恰好 \(9^r\) 个例外？](sparse-copies.md)

### 有理平移与数字对（3 篇）

同一个数字或数字对在若干平移上轮换检测；原数、平移数、无穷命中和正频率各有不同量词。

- [五个有理平移上的指定数字 7 和 8](weak-digit-translates.md)
- [五个有理平移对指定的 3、7 或 4、7 的无穷命中](weak-pair-recurrence.md)
- [每个含 7 的数字对能否在有限个平移上保证正频率](weak-pair-covers.md)

<a id="complexity"></a>

## 轨道观测、词熵与词复杂度（63 篇）

### 逼近整数、词柱与定向回返（14 篇）

从齐次返回的临界半径出发，再用有理平移、两次返回或多个观测器识别有方向的指定词。

- [固定的根号 2 与周期小数能有多相似？](periodic-distance.md)
- [几处数位修改能让代数数的前缀与多小分母的有理数相同？](rational-template-height.md)
- [避 7 周期词与真实平方根能有多接近？](periodic-word-square-residues.md)
- [固定代数数的十倍轨道在 Dubickas 临界半径附近回访多少次？](quadratic-integer-returns.md)
- [十倍轨道在 Dubickas 临界半径内的返回](supercritical-returns.md)
- [轨道熵给出逼近整数的半径](return-entropy.md)
- [把指定数字或字串写成有理平移的对称整数回返](shifted-seven-centers.md)
- [同一半径能否识别整个词柱？](shifted-word-radii.md)
- [从两次返回精确计算字串的最少平移数](shifted-word-return-pairs.md)
- [固定精度的齐次回返如何识别一个词无穷次出现](fixed-return-word-observers.md)
- [只观察一条无符号距离时，哪个十进制不动点最适合检测 7？](reflected-seven-entropy.md)
- [重叠窗口全部避开强迫 7 的词时，词熵还剩多少](trigger-window-entropy.md)
- [每个滑窗都不能强迫全部十字时的词熵](trigger-all-window-entropy.md)
- [一次无符号回返对长字串的熵门槛](reflected-word-rare-window.md)

### 直接观测原数的频数与截断范数（11 篇）

一支从频率、数字直方图和协方差反推词的出现；另一支用二次范数的同余、素数幂与相邻截断检测实际数字。

- [固定根号 2 的一种有限频率判据](fourier-criterion.md)
- [固定一个实数，检验一个指定的十进制数字串](general-fourier.md)
- [从两份十个数字的总次数恢复固定原数的尾数分布](digit-histogram-covariance.md)
- [用三个词的计数检测任意稀疏的数字 7](word-recurrence-covariance.md)
- [任意两个上限为 1/8 的十进位边缘都有均匀和耦合](uniform-sum-digit-coupling.md)
- [两个周期中心的真实二次范数中的大素因子](shifted-seven-norm-primes.md)
- [每个小数截断范数中的大素因子](shifted-norm-rough-part.md)
- [固定 √2 轨道的最大素数幂与统一模数](shifted-norm-capped-mass.md)
- [一枚素数和一个模根如何标出连续的 7](shifted-norm-prime-power-runs.md)
- [用相邻的二次范数辨认指定数字串](shifted-norm-word-primes.md)
- [固定根号 2 的三项公因数在两位都非 7 时恰有哪些值？](shifted-seven-three-gcd-spectrum.md)

### 词熵与乘数采样（11 篇）

从平移平方根的词熵进入倍数族、二的幂与素数采样。重点核对联合词库何时能够转回同一个原数。

- [小数位的长窗排斥能否推出正词熵？](entropy-tools.md)
- [有理仿射变换与同一个二次数域的十进制词熵](word-entropy-affine.md)
- [平移平方根的词熵与 Pell 模数中的近碰撞](word-entropy-quadratic.md)
- [怎样从一组乘数的覆盖证明单个数的词熵为正？](entropy-coverage.md)
- [把乘数限制为 2 的幂](power-multipliers.md)
- [从二的幂倍联合覆盖反推原数的十进制字串](entropy-inverse-power-cover.md)
- [固定代数数的联合词库下界与定向 7 的检验](joint-word-separation.md)
- [从素数倍数反推原数词熵，乘数要多小？](prime-sampling-entropy-threshold.md)
- [固定代数无理数的素数倍数中，长字串出现几次？](prime-multiplier-word-laws.md)
- [用对数个乘数的两位小数读出短弧碰撞](prime-probe-decimal-ladder.md)
- [从相邻乘数的共同碰撞反推原数](prime-probe-overlap.md)

### 低复杂度与词库的加法倍增（11 篇）

对照代数数的前缀界与多项式复杂度模型，再追踪二次范数、双和、分支及前缀扩张如何约束全词库。

- [代数无理数的前缀词数与多项式上界](local-prefix-complexity.md)
- [代数数的早期重复与汉明距离，一共能有多少个坏尺度？](first-repeat-exceptional-scales.md)
- [代数性怎样排除一个真正具有多项式词复杂度的数位模型](polynomial-complexity-and-algebraicity.md)
- [多项式词复杂度假设下，重复块的二次范数要用多少素数](polynomial-complexity-quadratic-repeats.md)
- [一个词复杂度为 $n^{1.01}$ 的大倍增比十进制模型](polynomial-word-doubling-model.md)
- [在有限素数集生成的进制中，代数数初始数字的线性分离](smooth-base-algebraic-digits.md)
- [固定一个实数，改变整数进制时，最大空档有多大？](varying-base-orbit-holes.md)
- [重叠词的模加法、二次范数与全词库](word-library-additive-growth.md)
- [四步交错路径给出的词库倍增下界](word-library-sum-core.md)
- [词库分支给出的双和上界](word-library-branch-upper.md)
- [用前缀窗口扩张全词库](word-library-sparse-transfer.md)

### 同一词对的第三种表示（16 篇）

按照输入词对、共用 Pell 范数、中心覆盖与进位来查找证明。模型文件用于检验能否从全词库直接推出前缀命中。

- [用有三种表示的词对检验低复杂度](word-library-triple-returns.md)
- [同一首段平移在远处需要多少个窗口](word-translate-localization.md)
- [稠密首段平移的十进制中段必须有短周期](word-translate-cores.md)
- [低复杂度假设下，混合词和在成段的尺度上几乎没有重合](word-mixed-sum-good-scales.md)
- [不同首段标签的词和能靠多近](word-mixed-near-collisions.md)
- [从同一批远起点认证一整段尺度的混合和亏损](word-translate-phase-packets.md)
- [四个十进制窗口的词和何时完全相同](exact-word-sum-carry.md)
- [根号二的远词碰撞如何在相邻位置与词长间传递](word-collision-family-data.md)
- [周期中段怎样约束两条真实的远处匹配](word-translate-core-witnesses.md)
- [同一输入的两条 Pell 误差与周期有理点](word-triple-shared-norm.md)
- [一个长差词出现，可以计入多少个不同的短词](word-triple-fibres.md)
- [从有限前缀认证全词库的三表示比例](word-triple-coverage.md)
- [单条十倍轨道能承接多少个输入](word-triple-orbit-targets.md)
- [同步平移碰撞能覆盖多少个实际输入](word-triple-periodic-centres.md)
- [从单次回返得到两种表示，再给第三种表示计数](word-triple-dispersed-carries.md)
- [有全词库倍增、前缀却完全没有三表示的十进制数](word-triple-model.md)

<a id="returns"></a>

## 单次 Pell 回返与临界窗口（21 篇）

### 可变滞后、分散中心与单次见证（6 篇）

考虑每个中心仅命中一次时可以累积多少信息，再追踪同一理想内的间距及可变滞后的反例与有限枚举。

- [一种中心只命中一次，也能累计词复杂度](single-pell-coefficients.md)
- [所有小高度有理仿射中心的三表示输入总量](single-pell-integer-centres.md)
- [单次 Pell 回返的见证间距与范数因子](single-pell-spacing.md)
- [单次 Pell 回返、轨道闭包与五个反复出现的数字](single-pell-lag-orbit.md)
- [可变滞后的近线性命中与十进制遗漏](single-pell-moving-lag-model.md)
- [原数单回返的有限尺度见证](single-pell-lag-data.md)

### 固定最大滞后的精度与多个见证（8 篇）

固定 h 后对照满系数区间、十进制指定首尾和多系数同时返回；显式枚举另列于末项。

- [满系数区间的精度边界与多个见证的总跨度](fixed-h-orbit.md)
- [固定最大滞后的粗精度计数等价于实际词数](fixed-h-word-advance.md)
- [定量子空间定理给出的晚起点与例外尺度](fixed-h-late-advance.md)
- [全系数回返的时间间距与 Pell 主理想分离](fixed-h-coefficient-patterns.md)
- [同一尺度全部指定首尾位的 Pell 回返](fixed-h-decimal-patterns.md)
- [奇 Pell 分母的单侧旋转与平衡后的双窗口](fixed-h-pell-rotation.md)
- [同一尺度上多个系数同时突破一倍位数](fixed-h-simultaneous-lift.md)
- [固定最大滞后的原精度枚举](fixed-h-return-data.md)

### 临界泊松律与超对数窗口（7 篇）

依次查看一次命中、相邻尺度、精度调整和高斯波动的量词。临界整数枚举单独列出，可与渐近陈述对读。

- [固定平方根的近起点窗口：临界回返数的泊松律](fixed-h-critical-poisson.md)
- [相邻尺度的联合极限及一次细化后的存活数](fixed-h-poisson-scales.md)
- [临界窗口的有限整数枚举](fixed-h-poisson-data.md)
- [超对数窗口的平方根回返数](fixed-h-superlog-poisson.md)
- [超对数窗口中的曲相位估计与一次命中](fixed-h-superlog-cover.md)
- [超对数窗口的离散相位傅里叶估计](fixed-h-superlog-arithmetic.md)
- [超对数临界窗的短簇与稍宽精度下的高斯波动](fixed-h-superlog-structure.md)

<a id="short-arcs"></a>

## 短弧、短滞后与单个素数步长（36 篇）

### 短弧碰撞与按滞后计数（5 篇）

先从原数的碰撞对数看词熵目标，再区分固定原数、移动乘数平均、短周期词与部分商有界的模型。

- [固定平方根的短弧计数能否节省一个幂次](pell-short-arcs.md)
- [短弧碰撞中可以排除多少对](pell-lag-counts.md)
- [在移动乘数区间中，Pell 短弧的平均与方差](pell-modular-counts.md)
- [短弧碰撞来自哪些周期词？](pell-collision-inverse.md)
- [部分商有界、绝对正规与短弧计数](pell-bounded-quotients.md)

### 短滞后分解与素数步长（10 篇）

由长 0、9 段分出原始命中和复制，按三角形关系转到单个素步长，再细化分子约分与时间频谱。

- [同一个平方根的短滞后总计数](short-lags.md)
- [短滞后中完全没有复制的尺度占多少](short-lag-replica-law.md)
- [同一起点的不同滞后怎样同时命中](short-lag-sieve.md)
- [量化所有短滞后共有的长 0、9 段](short-lag-quadratic.md)
- [只保留长度不足六倍字长的游程，短滞后仍可高度集中](short-lag-shallow.md)
- [只用一个公步长的滞后来控制全部短滞后](short-lag-triangles.md)
- [一个素数公步长上的短原始命中](prime-strides.md)
- [素数公步长能改变多少短原始命中](prime-stride-primitive.md)
- [一个素数公步长中的分子剩余类与 Pell 范数](prime-stride-arithmetic.md)
- [素数公步长的时间频谱只留下零频附近的质量](prime-stride-spectrum.md)

### 多个素步长的共同分母和移位（5 篇）

素数簇与插值给出若干移位共用的分母约束，临界构造用于衡量仅凭多移位逼近能取得的强度。

- [由三个邻近素数选出共同的 Pell 分母间距](prime-stride-clusters.md)
- [多个相邻素数给出几乎线性的共同分母间距](prime-stride-interpolation.md)
- [任意多个固定移位上，近有理分母的临界指数可达](prime-stride-sharpness.md)
- [整数矩给出各维数下一致丢番图元组的显式构造](uniform-diophantine-tuples.md)
- [任意 $d+1$ 个向量移位的同时逼近](uniform-tuple-obstructions.md)

### 完全既约孤立命中的局部范数（9 篇）

以同一时间块中的行作比较，跟踪范数的最小公倍数、平方类、互素因子和行列式。判别式与孤立行模型限定这种方法的适用范围。

- [每个素数组都可同时出现许多完全既约的单点游程](prime-stride-isolated.md)
- [同一时间块里，不同短原始游程的 Pell 范数能共享多少因子](prime-stride-norms.md)
- [同一时间块中，两条 Pell 范数能共享多少素因子？](local-norm-lcm.md)
- [长时间块中的 Pell 素因子数与素数公步长的选择](local-norm-pools.md)
- [完全既约孤立命中的时间图与四点交比](local-norm-isolated.md)
- [完全既约孤立命中所允许的 Pell 范数平方类](local-norm-primes.md)
- [完全既约的孤立命中给出怎样的乘法 Sidon 性质](local-norm-determinants.md)
- [单个大素数幂能支持多少个不同的孤立命中](local-norm-dominant-primes.md)
- [固定判别式 8 与有限组命中的私有素因子](local-norm-discriminant.md)

### 池外大素因子与实际素范数（7 篇）

考察每行各自带有大素因子的情形。分别按乘法阶、二次型方向、周期数字段与局部筛拆分，并保留同域模型。

- [一个公步长上的私有大素因子与素数范数](private-prime-norms.md)
- [私有大素数幂在真实时间图中允许怎样的乘法阶？](private-prime-graphs.md)
- [私有素数的 Pell 表示不能过于靠近低高度有理方向](private-prime-quadratic.md)
- [真实范数的大因子中，周期数字段能有多长？](private-prime-digits.md)
- [完全既约的素范数与分母的十进制导子](private-prime-sieve.md)
- [精确的十进制分母、孤立命中与可同时避开的射影剩余类](private-prime-rough.md)
- [有限表能否在同一实二次域中同时给出私有大素因子？](private-prime-field.md)

<a id="norms"></a>

## Pell 单位指数、素数行与稀疏范数（97 篇）

### 单位窗口的导子、格及提升（9 篇）

从平衡单位指数的共同导子条件出发，检查不同素数幂层能否选取一致模型，以及祖先格和二阶矩记录了哪些行。

- [不同素数范数的 Pell 单位指数能否同时落入短窗口？](pell-unit-windows.md)
- [同一时间块中 Pell 单位短窗口的角度与代数关系](unit-window-geometry.md)
- [公共导子上的单位指数能否随时间按一个固定规律变化？](unit-window-common.md)
- [同一个 Pell 指数在公共分母的各个素数幂层上受多少限制？](unit-window-sieve.md)
- [各素数幂层独立选模型时，短窗口的一致性](unit-window-agreement.md)
- [共用两个整数参数时的素数筛](unit-window-joint-sieve.md)
- [固定根号二时，公因子和短窗口可以分辨到什么精度？](unit-window-resolution.md)
- [真实短向量在分母格的哪些祖先中存活？](unit-window-lattice.md)
- [从某个实际分母回看最后几层，二阶矩究竟数了什么？](unit-window-lifts.md)

### 素理想相位、共同返回与分辨率（10 篇）

把单位指数写成实相位或有限导子上的剩余类；遇到近邻、高频或共轭方向问题可沿本组追踪。

- [素理想生成元的实相位决定十进制右端点](unit-window-prime-phase.md)
- [把全部素数范数行数恢复成有限的 Hecke 特征和](unit-window-fourier.md)
- [真实平衡指数在公导子和各自素理想中的共同返回](unit-window-common-return.md)
- [素数相位的近邻与指定分母的傅里叶分辨率](prime-window-bandwidth.md)
- [每条真素数行的私有素理想、乘法群阶与平衡指数](prime-window-private-unit-order.md)
- [一个真实素数的共轭方向由原公因子区分到什么程度](prime-window-own-orientation.md)
- [同组分母因子在公共模数的核与私有素数域中的像](prime-window-common-kernel.md)
- [公共导子需要多深才能分开同组因子的子集乘积](prime-window-common-resolution.md)
- [除去任意十进制旋转后的乘法阶](prime-window-decimal-quotient-order.md)
- [指数随尺度变化时，小乘法阶素数的倒数和](prime-window-order-sieve.md)

### 真实素数行的间距、时间与有限证书（8 篇）

短链间距给全部相应素数行的上界。实测命中、因子证书和相位覆盖只涉及各文指明的尺度。

- [所有公步长都有很多素数范数时的时间结构](prime-window-time.md)
- [固定滞后的最短间距、全部素数行的次项与长链筛](prime-window-tight-chains.md)
- [全部真实素数行的平均间距：模 231 与模 357](prime-window-gap-graph.md)
- [既约命中链上重复的间距与修正词](prime-window-periodic-gaps.md)
- [所有尺度中重复的素理想与有相近素数的行](prime-window-cross-scale-primes.md)
- [四个十进制尺度上的短滞后命中和同起点见证](prime-window-short-data.md)
- [原始 Pell 范数的额外合数证书](prime-window-factor-certificates.md)
- [五个尺度上，真实父行的源端能否由小分母有理数解释](prime-window-phase-coverage.md)

### 端点关联图、短弦与同余符号（11 篇）

当多行共享端点或形成回路时，查这里的相应素理想、短差平方类、二次剩余和端点恢复。

- [同一条十进制轨道上的端点图与私有素因子](prime-window-incidence.md)
- [全表共用的物理时间顶点与后续真实私有素理想](prime-window-physical-graph.md)
- [在本组的一个真实私有素数模下同时比较两个端点](prime-window-spread-edges.md)
- [同一个实单位窗口内的真实四圈在后续素数处有多少不同取值](prime-window-cycle-packets.md)
- [同一端点的素数范数与二次剩余符号](prime-window-endpoint-symbols.md)
- [同一右端的私有素理想给出哪些有理根](prime-window-endpoint-sieve.md)
- [从平行短弦恢复两个时间下标](prime-window-chord-recovery.md)
- [真实短差的平方类与重复周期](prime-window-short-squareclasses.md)
- [短差范数的平方自由核至少有多大](prime-window-short-side-heights.md)
- [同端真素数行的短弦范数、分裂素因子与父素数差](prime-window-star-characters.md)
- [共线父素数的两两差值各自含有多大的互素因子](prime-window-collinear-differences.md)

### 同端点的分式高度、相位与代数曲线（8 篇）

同一端点处的平衡角和分式高度导向单位相位矩阵及曲线计数，也可按同一 Pell 指数继续细分。

- [同一右端上平衡 Pell 单位的共同分式表示](prime-window-endpoint-height.md)
- [用半单位和 Ridout 定理确定共端分式的高度](prime-window-exact-height-ridout.md)
- [一个素数步长同时给所有端点选出分母可逆的 Pell 分式](prime-window-unit-denominators.md)
- [真正的平衡角在同一端点附近能相聚多少次](prime-window-normalized-angle.md)
- [用起点和端点共同检验真实单位相位](prime-window-cauchy-phases.md)
- [真实 Pell 单位指数与有限域隐式曲线的交点](prime-window-beatty-curves.md)
- [一个端点上一条固定次数曲线能容纳多少行](prime-window-algebraic-curves.md)
- [同一终点、同一 Pell 指数下的素数簇](prime-window-uncolored-sources.md)

### 真实范数的加法能量、分离与算术级数（9 篇）

区分原行表与所有两幂差分母。由固定阶近加法关系进入端点分离、同余占用和固定指数下的等差数列覆盖。

- [所有尺度实际范数的有限阶近加法能量](prime-window-norm-energy.md)
- [同端素数范数的任意项数加法分离](prime-window-norm-sums.md)
- [同一右端点上的加法立方与真实合数范数](prime-window-endpoint-labels.md)
- [从多个真实范数的近关系到两个精确整数等式](prime-window-truncated-moments.md)
- [全部尺度的三个真实范数无法构成近等差数列](prime-window-global-progressions.md)
- [固定单位指数下，多项式长度的等差数列能覆盖多少实际素数](prime-window-prime-progressions.md)
- [任意次数实代数无理数的整数范数值也排除近等差](prime-window-algebraic-norm-separation.md)
- [实代数数的齐次范数在晚时间块中的模圆弧占用](prime-window-algebraic-norm-arcs.md)
- [实际范数在短区间里的同余占用数](prime-window-prime-residues.md)

### 实际范数的十进制表示与分段覆盖（6 篇）

从短尾数和二、三段十进制旋转扩展到任意固定段数，同时跟踪覆盖对象与范数的数位精度。

- [真实 Pell 范数及其因子的十进制数位精度](prime-window-norm-digit-precision.md)
- [实际 Pell 范数不集中在短有理代表的全部十进制幂陪集中](prime-window-short-mantissas.md)
- [两段任意旋转的短十进整数在真实 Pell 范数里的组平均](prime-window-two-packets.md)
- [三段任意旋转的 Pell 范数剩余类](prime-window-three-packets.md)
- [任意固定段数的 Pell 范数剩余类](prime-window-many-packets.md)
- [困难平方剩余类的段数，以及固定根的素数范数实现](prime-window-packet-coverage.md)

### 周期模板、长游程与共端素数（12 篇）

按周期模板定位行，再检查标签平移、短弧障碍、同源或共端游程的计数。

- [贯穿真实素数行两端的有理周期](prime-window-parent-templates.md)
- [最短周期模板的十进制到底长什么样](prime-window-mechanical.md)
- [根号 2 的平行模板怎样确定 Pell 单位指数](prime-window-template-indices.md)
- [短周期模板上的原始单行计数](prime-window-template-orbits.md)
- [周期模板的短弧计数与小周期障碍](prime-window-template-fourier.md)
- [一个短平移怎样控制同一模板的全部标签](prime-window-template-differences.md)
- [每个滞后自选陪集时的原行与模平方的周期](prime-window-lagwise-templates.md)
- [从父行两端的整数见证恢复根号二原数的本原周期](prime-window-native-grid-phases.md)
- [同一有理相位附近的真实素数行](prime-window-rational-runs.md)
- [周期段内共用一个端点的真实素数行](prime-window-run-primes.md)
- [同源两条素数行之间的长区间和标签真周期](prime-window-run-sieve-extension.md)
- [固定起点时块后，大周期行在时间和标签上同时稀疏](prime-window-block-period-height.md)

### 步长间的同步、稠密陪集与斜率筛（12 篇）

从单个步长的标签斜率进入多步长的联合周期、共用有理相位和整数见证；可约幂的割线方法单独列在组尾。

- [固定一个步长的标签斜率与端点返回](prime-window-single-stride-ramp.md)
- [用整类标签的跨度筛去中间周期](prime-window-ramp-sieve.md)
- [非零斜率的实际素数筛与截距周期共因子](prime-window-ramp-factors.md)
- [用截距的两个互为周期的指标控制 \(s v\)](prime-window-dual-periods.md)
- [四个固定素步长的单位指数同步](prime-window-joint-periods.md)
- [相邻滞后的 Pell 联合周期与四条素数边](prime-window-near-periods.md)
- [多个稠密素数陪集迫使原数出现同一个短周期](prime-window-cross-stride-periods.md)
- [不同步长的稠密素数陪集迫使同一个显式乘数反复逼近整数](prime-window-cross-stride-interpolation.md)
- [用一个预先确定的整数同时计数局部陪集清单中的素数原行](prime-window-overlap-sources.md)
- [多项式大小的有理相位能解释多少条原行？](prime-window-subgroup-arcs.md)
- [小截距直线上的可约幂代换与真素数行](prime-window-power-factors.md)
- [任意真实割线上的可约幂与素数行](prime-window-rich-power-branches.md)

### 素数行的替代模型与筛法边界（5 篇）

这些模型保留部分真实行的必要条件，可用来辨认单靠局部筛、图关系或高提升斜坡会遇到的障碍。

- [大素数幂提升可以产生多少条完全既约孤立行？](prime-window-square-shadow.md)
- [小素数筛能否排除平方分母构造](prime-window-rough-shadow.md)
- [强有理逼近精度界与互相隔开的素数范数筛候选可以同时成立](prime-window-fragmented-shadow.md)
- [同时保留公共导子、完整的圈关系与近加法能量的素数反例](prime-window-biclique-barrier.md)
- [高提升斜坡的 Pell 系数和真正素数的有限尺度模型](prime-window-pell-ramp-content.md)

### 代数尾部同时逼近与跨尺度深窗口（7 篇）

由代数方程和多起点共用分母，比较单尺度与多数尺度的有理逼近精度，以及 S-单位位移下的推广。

- [代数数的数位尾部能否以指数精度贴近低高度代数方程？](algebraic-tail-vectors.md)
- [同一个代数数在多个十进制起点上的共同逼近分母](prime-window-shift-clusters.md)
- [代数无理数在多数十进尺度上远离小分母有理相位](prime-window-scale-ridout.md)
- [固定平方根的十进尾部，极长逼近所需的最小分母](prime-window-interval-scales.md)
- [同一尺度上，每个代数数尾部达到每档精度要多大分母？](prime-window-additive-precision.md)
- [有理 S-单位位移下同时逼近多个代数数的分母](prime-window-sunit-precision.md)
- [跨尺度的深周期窗口与有界部分商](prime-window-deep-scales.md)
