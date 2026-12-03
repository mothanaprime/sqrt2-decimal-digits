# Lean 证明与复算

[正峰比例](DecimalBlocks/CarryPeakTradeoff.lean)检验凸组合增益、递减权求和及比例推论。[素数读回](DecimalBlocks/CarryPrimeRead.lean)核验三张解码表、倒读唯一性和四段估计的最后不等式。[有理秩](DecimalBlocks/CarryResetRank.lean)检查升幂、同余与行列式估计中的局部步骤。整数 FFT、渐近分析、自动序列及自然边界论证另见各专题。

[固定倍率窗](DecimalBlocks/CarryAnnular.lean)核对有序对覆盖、标量吸收及超线性费用截断。[晚窗正峰](DecimalBlocks/CarryResetLatePeaks.lean)核对格距、局部计数和二倍尺度费用。圆积分、渐近量词和二次域分离仍见书面证明。

[镜像能量](DecimalBlocks/CarryMirrorEnergy.lean)和[有限前缀](DecimalBlocks/CarryMirrorPrefix.lean)检验局部代数、选根不等式与长期下界的末步。[原平方进位](DecimalBlocks/CarryAffineSquareRigidity.lean)及[有符号平方对](DecimalBlocks/CarrySignedPairDigits.lean)核对矩估计消元、进位计费和求和等环节。圆积分、截断、极限及真实数位计算仍分别依赖书面证明与整数程序。

[半区平衡](DecimalBlocks/CarryHalfBalance.lean)检查八边形内含、极值、两组振幅常数、卷积的代数重排、逆推不等式与镜像峰值。[混合和](DecimalBlocks/CarrySparseMixed.lean)检查交错码与表示数的局部算术。极限及反例构造保留为书面证明。

[移动递推](DecimalBlocks/MovingRecurrence.lean)核对抽屉数量、单因子增长、范数和见证间距。[模数弧](DecimalBlocks/CarrySpikeArcs.lean)核对绕数、零切口、倍转移和范数。[两相位](DecimalBlocks/CarryTwoPhaseDiameter.lean)、[滤波内根](DecimalBlocks/CarryFilterRoots.lean)和[重复和值](DecimalBlocks/EndpointRepeatedSwitchSums.lean)核对各稿局部代数及不等式。子空间定理应用、两层计数、连续选根、内根数值证书和 Parseval 推导见书面证明或程序。

[大振幅次数](DecimalBlocks/CarryAbelSpikes.lean)核对标签、有限加权求和、单步比较和迭代。[尖峰还原](DecimalBlocks/CarrySpikeReconstruction.lean)核对线性化及有限路径排除。[末次跨界](DecimalBlocks/CarryTerminalRank.lean)核对公共根障碍与消元。[九谐波门槛](DecimalBlocks/PellHarmonicThreshold.lean)核对插值、误差和最终计数不等式。无限极限、矩形满秩定理应用、维数及完整数值证书另有书面证明或程序。

[单条二阶差](DecimalBlocks/CarryAmplitude.lean)核对平方差展开、两种模数的局部解码、特征二下的倍下标公式、阈值及范数比较。[有理秩](DecimalBlocks/CarryPairSpecialization.lean)检查系数比较和首项不消去。[九谐波](DecimalBlocks/PellNineHarmonics.lean)检查逐点界、九点轨道和 Abel 求和中的代数式。子空间定理的区间费用推导、联合秩的无限结论及频率极限仍用书面证明。

[联合进位秩](DecimalBlocks/CarryJointDifferenceRank.lean)证明高次系数公式和公共移位空间的秩界。[两组进位](DecimalBlocks/CarryShiftLinearRank.lean)检查平方差消元、次数界和整数进位估计中的局部不等式。[Pell 双模逆](DecimalBlocks/PellReciprocalCollision.lean)与[三列关系](DecimalBlocks/PellTripleResonance.lean)检查逐行算术和区间推断。无限级数的独立性讨论、渐近分布和样本消元另有书面推导或程序。没有形式化证明原数无限见 7。

[进位平移](DecimalBlocks/CarryShiftSeparation.lean)验证模 97 歧义强迫 7、两次平移消歧及完整候选非真分支的倒读整除矛盾。[多平移论证](../carry-shift-separation.md)中的自动序列、超越性与递推阶估计采用书面证明。

[错误分支熵](DecimalBlocks/FoldedEntropyGap.lean)验证三组圆距离、好相位弧长和熵常数的整数比较。[有限图和完整熵推导](../folded-false-branches.md)另有书面证明。

[两路根检验](DecimalBlocks/FoldedRootColumns.lean)核验整数范数分离与掩码上界。[临界反例、密度与覆盖](../folded-root-columns.md)另有书面证明和整数复算。

同模块的 single_step 还检查单路相邻两次的根编号与整数平移传递。末尾零数筛和失败密度见书面证明。

[无近整数限制](DecimalBlocks/UnguardedFold.lean)核验小根族的方程、间距和截断传递。[计数和维数](../unguarded-fold-spectrum.md)仍为书面证明。

[转向树](DecimalBlocks/FoldedSwitchTree.lean)验证共因子间距和转向时刻的局部不等式。[枚举定理](../folded-switch-enumeration.md)主体仍为书面证明。

[单路二次检验](DecimalBlocks/FoldedMonic.lean)核验残差跳变、最优因子 2 的局部不等式、隔离版的相邻传递、交点展开和三式行列式小值归零。另核局部长度不等式及 1/12 的有理常数计算。转向计数与下密度极限尚未形式化。[级数与读长](../single-folded-monic.md)仍为书面证明。

[三次卷积的误差传递](DecimalBlocks/TentSeven.lean)验证两个候选距离各误差不超过 1/20000 时的无误报界、漏报区间、两位后强制报出及两路逐位查表的唯一性。多项式系数与实际截断误差另用[整数脚本](../cubic_tent_crosscheck.py)复核。

[逐位滤波](DecimalBlocks/DigitFilterBridge.lean)核验九次式、两张余数表、有限加权和及双滤波。该模块的 infinite_hits_of_table_values 还验证了无穷求和与反证。假设原值不在给定实子域、两路表值都在该域，便能推出 7 的位置集合无限。[统一改写](DecimalBlocks/DigitRecodePade.lean)核验截断代入与重数传递。Mahler 值、线性无交、子空间定理和渐近结论仍为书面证明。

[尾部多项式关系](DecimalBlocks/TailPade.lean)核验放大维数、替换行计数、形式级数除去常数项为一的线性因子。[外幂主定理](../sharp-tail-pade.md)仍为书面证明。

[Hankel 数位矩阵](DecimalBlocks/HankelCarry.lean)验证十进制整关系除根、质量与卷积传递。[单段定理](../digit-hankel-rank.md)还用到线性代数与 Ridout。

[典型乘法阶](DecimalBlocks/TypicalPrefixOrder.lean)核验四分点平移、整除与重数预算。[专题](../typical-prefix-order.md)另给区间计数及其假设。

[截断倒数](DecimalBlocks/ReciprocalTransition.lean)核验任意阶 Taylor 余项、平方根跟随恒等式及邻近分母相位。渐近分离另见[完整证明](../reciprocal-word-transition.md)。

[重开冲突](DecimalBlocks/RestartConflict.lean)证明间距至多二的匹配链不折返，以及有限窗末端矛盾。报告格和四枚分组另见[完整证明](../restart-conflict-packing.md)。

[共同候选的局部传递](DecimalBlocks/PrefixConflict.lean)核验整数差稳定、规范右尾的取等、平台期和累计漏失推论。图的核验与完整证明见[前缀兼顾比例](../eight-conflict-rates.md)。

[联合计数](DecimalBlocks/EightJointSpectrum.lean)验证五条线性限制的切片和稀少整数对的分解。[图计算、谱估计和渐近证明](../eight-joint-spectrum.md)

[八行报告的误差](DecimalBlocks/EightObserverEdits.lean)核验相同段拼接的损失上界、二元候选至多两种和早期边界间距。[十进格计算与完整证明](../eight-observer-edit-distance.md)

[联合名单的局部引理](DecimalBlocks/WordHitSwitch.lean)验证双命中后两行都离开词柱、换行系数范围、相邻差确定整数，以及三项费用合并后的平方根界。[换行证明](../word-hit-label-switches.md) · [周期预测](../periodic-word-mask-distance.md)

[一个词的位置能恢复多少原数字](DecimalBlocks/MaskPrefixComplexity.lean) 核验两条半开弧的反向见证、删一行仍可区分、圆周短差逐步乘十，以及连续 N 列将 N+k−1 位压到相邻候选。后半核验递归中两种进位都有安全选项和自动机对齐块抽屉。子空间区间定理、后缀总数和误差渐近见[恢复算法](../word-mask-reconstruction.md)与[预测误差证明](../automatic-mask-error-count.md)。[十行长除模块](DecimalBlocks/HundredOneLateWindows.lean)还验证了九行、四种起点相位下全部 324 种相邻阳性规则的实数取整与完整分类。[七项可行规则](../hundred-one-joint-hit-certificates.md)

[十行平移的四位长除法](DecimalBlocks/HundredOneLateWindows.lean) 从商块的整数公式直接核验 1,010,000 个状态与输入，证明两条自环的最近整数递推及非零差分计数。给定[平方展开的总预算](../hundred-one-sparse-branches.md)，模块推出每个前缀的下界 $8N\le27(4H+5)^2+5$。这里 $H$ 是十行中至少有一行出现 7 的四位块数。 对六个指定非零平移同块出现 7 的情形，Lean 从商块计算出全部十一种可能状态，并确认原数的整块等于 9075。 模块也证明平移后的整系数多项式差可除以 101，以及四位移位保持其模 101 的非零余数；这两步用于[一般次数的十行计数](../hundred-one-typical-late-windows.md)。

[固定自动目标](DecimalBlocks/AutomaticLagTarget.lean) 证明在给定长度的整数区间内对齐各行同余、排除首两位颜色重合，以及不同证书受错位影响的计数。[二进下标构造](DecimalBlocks/DyadicLagTarget.lean) 核验四位循环的有限进位、所需赋值和代数恒等式。[定量逼近的有限算术](DecimalBlocks/LagRidoutAnnuli.lean) 核验局部精度不等式、平面斜率消元和三坐标指数。自动数的完整构造、极限和外部子空间定理的应用见[固定目标的证明](../automatic-uniform-lag-target.md)和[例外尺度推导](../lag-ridout-annuli.md)。

[五块的逐位选择](DecimalBlocks/UniformMovingTargetBlocks.lean) 核验九条个位限制的选择、相邻行高部相等及通过有限扩展保留五块目标。该模块也证明了七块所用的选窗步骤：六行各至多跳变一次时，八个不交候选窗里至少有两个全程恒定。[七块进位区间](DecimalBlocks/SevenBlockCarryIntervals.lean)核验带符号的整商更新、进位区间宽度及一组八块的反向例子。六、七块证明还用了独立运行的 C++ 有限分类及低位区间的拼接。一般有限图的多项式结论仍为书面证明。[五块构造](../uniform-moving-target-blocks.md) · [六块](../six-block-coverage.md) · [七块](../seven-block-moving-target.md)

[大于各凸包宽度的间隙](DecimalBlocks/RegularGapEndpoints.lean) 证明替换为各段的两个真实端点时，实轴上的这类空隙保持，并核验了重复数位块的仿射求值。[各段长度的取值](DecimalBlocks/LagPhaseLengths.lean) 给出可用步长固定时前段和的最大值。有限图到极值正则语言的构造和最终有理多项式定理采用[书面证明](../regular-language-dilation-gaps.md)。

[十一倍数的长除法](DecimalBlocks/ElevenForcing.lean) 核验 7017177 的全部起始余数及零至八位的强迫词数。[移动下标差](DecimalBlocks/MovingLagSeven.lean) 核验 78 与 98 的圆周格覆盖、99 个两位目标的反例与间距一时两位周期相位之间的最大值。[乘数的整除限制](DecimalBlocks/DivisibleFirstDigit.lean) 和[全 7 首击](DecimalBlocks/FirstSevenDivisibility.lean) 检验范数清单、余类费用及模 16 递推。[后缀置换](DecimalBlocks/FirstSevenSuffix.lean) 检验 Pell 差的因式分解、两个单位的消去和归一化恒等式。实数等分布、赋值估计及无穷尺度的选择见[后缀定理](../first-seven-prescribed-suffix.md)，最大空弧的整段证明见[十一倍数专题](../short-eleven-forcing.md)。

[首个周期词乘数](DecimalBlocks/PeriodicTargetFirstHit.lean) 核验十个常数字的范数下界、两侧种子、单位同余和精确常数表。由有限范数轨道得到的极限与分布见[完整证明](../periodic-target-first-hit.md)。

[两行稀疏修正](DecimalBlocks/SparseOffsetSpacing.lean) 核验清分母消去、双边误差、相位同余、单幂的对角分类，以及每处失配至多影响两个相邻两位窗。[可用的高位区间](DecimalBlocks/HighSparsePowerOffsets.lean) 核验相邻有理逼近的行列式、末分母的乘积预算、可动模数在有限处约去的因子，从两侧读出全 7、全 0 或全 9 的取整公式，以及 Vaughan 三项指数和素模数的严格余量。[固定偏移的反射](DecimalBlocks/ReflectedSevenAlphabet.lean) 核验全部 1,024 个数字表的有限分类、反射复合，以及改一位的周期目标所需的互素性。Vaughan 素数和、Ridout 定理、子空间定理及利用无限轨道的步骤在对应专题中给出书面证明。

[稀疏十幂修正池](DecimalBlocks/SparsePowerCorrectionPool.lean)核验十进前缀余数与网格标签的对应、二维网格对任意实数平移后的开矩形覆盖，以及系数 9 所用的同余和平移恒等式；具体格点覆盖由[整数平方根脚本](../sparse_power_correction_pool.py)复算。

[二次多项式位置](DecimalBlocks/QuadraticPositionMasks.lean)核验完成平方与分裂乘积恒等式、非平方判别式的零点与平方整除及外部失配数下界的实数不等式。[平方进位和奇数字](DecimalBlocks/EvenBaseSmallDigitPremium.lean)核验进位预算、加权交叉项和奇积的存在。[前缀的候选分支](DecimalBlocks/BeattyPrefixBranches.lean)核验互反余数及一步分支的算术核心。[多个代数数共用同一乘数](DecimalBlocks/JointBeattyWords.lean)核验由余类构造该整数、取整和各坐标的半开词柱。[可变进制](DecimalBlocks/VaryingBaseOrbitHoles.lean)核验差分误差回推和覆盖半径扰动。乘法表与筛法、渐近次项和最大空档分布仍用各专题的书面证明。

[ReadbackResamplingBound](DecimalBlocks/ReadbackResamplingBound.lean) 证明长度 20 的圆上三角函数的返回不等式、有限求和及达到最优常数的二周期。独立改位后的概率极限和九字母模型见[稀疏重抽专题](../readback-sparse-resampling.md)。

[OverlappingReadback](DecimalBlocks/OverlappingReadback.lean) 核验两次取整的中心误差、模 10 整数代表和相邻代表沿成功段严格乘十。十进块的进借位、7 的错位计数和稀疏检查链见[连续后块读回的证明](../overlapping-digit-readback.md)。

[PeriodicEditWindows](DecimalBlocks/PeriodicEditWindows.lean) 证明每次插入、删除、替换最多增加与窗口长度相同数量的新词。若至多 $2F+1$ 个位置已标记，其余窗口都原样来自候选或两个常值词，模块也给出了真词库大小的上界。[编辑距离、真实读回行与计数范围](../rational-template-height.md)

[CenteredSixDigitPhase](DecimalBlocks/CenteredSixDigitPhase.lean) 核验背景 6 时三种相位的全部数字对费用。[InteriorCarryPhases](DecimalBlocks/InteriorCarryPhases.lean) 验证正负尾费用及背景 8 的九步循环。[WordPairCarryOrbit](DecimalBlocks/WordPairCarryOrbit.lean) 给出一般分母上的余数幂提升和整周求和。[RationalTemplateAverage](DecimalBlocks/RationalTemplateAverage.lean) 证明任意有限族模乘网格可共用一个乘数达到距离下界 $2/9$。各专题中由真实平方根到窗口的解析估计及一般次数的模板距离采用书面证明。[任意指定词](../word-pair-carry-orbits.md) · [移动有理模板](../rational-template-height.md)

[WeightedDecimalCarry](DecimalBlocks/WeightedDecimalCarry.lean) 证明任意长的十进数字对列表都满足加权进位常数 66。核验包括 81 种正数字对、60 个乘积和的递推、210 个小进位转移和任意大的其余进位。[PositiveSevenWeightedCarry](DecimalBlocks/PositiveSevenWeightedCarry.lean) 对原数的 7 另加 $9/5$ 权重，验证相应的常数 72 及 280 个小进位转移。[原数上的条件推论](../decimal-seven-positive-carry.md) · [在原数及补数字上的应用](../decimal-digit-seven-carry-potential.md)

[PairCollisionExcess](DecimalBlocks/PairCollisionExcess.lean) 证明两项和的有限集合估计，包括反射交集到平移重叠的单射、轻和值的求和以及重和值中短对的重复计数。[CriticalBinarySpectrum](DecimalBlocks/CriticalBinarySpectrum.lean) 证明无序表示增加时的逐行进位下界、其有限求和及谱估计所用的绝对值界。[LowOddCarry](DecimalBlocks/LowOddCarry.lean) 检验十进制低进位的系数 18、38、七种小奇数积、换成固定长度数字串时的因子平方界，以及取平均进位 4 时的逐窗端点计数。该模块也证明三种不同起点给出的三步路、起点到路径的单射与给定中边的路径计数。$N^{1/6}$ 结论的尺度优化、累计测度比较，及十进制加权测度上的 Fourier 分析在专题中给出书面证明。[二进制证明](../critical-prefix-sum-collisions.md) · [十进制证明](../decimal-low-odd-carry.md)

[BinaryConvolutionMass](DecimalBlocks/BinaryConvolutionMass.lean) 验证平方进位的有限求和、二进制奇偶下界、三个分段线性函数的网格不等式、18 次及 30 次 Fourier 权函数的有理数证书，并用原生整数计算独立复算八个大前缀计数。[BinaryPrefixBridge](DecimalBlocks/BinaryPrefixBridge.lean) 从真实数位定义验证前 32 位内的两张例外表，以及从锚点计数、计数单调性和大 $N$ 根式比较得出的覆盖。[PowerConvolutionMass](DecimalBlocks/PowerConvolutionMass.lean) 验证相邻偶次矩的加权 Cauchy 不等式和三个奇频的有理端点证书。[CoefficientDifferences](DecimalBlocks/CoefficientDifferences.lean) 验证有限差分的进位递推、符号门槛、奇偶变化次数和总变差恒等式。整数尾到极限测度的推导、测度的 Fourier 不等式、由 Bernstein 系数推出三角多项式非负的分析步骤采用书面证明。[全前缀定理与八个计数](../sqrt2-prefix-exceptions.md) · [平方根的 Fourier 证明](../binary-sqrt2-fourier-liminf.md) · [全部次数的统一质量界](../power-convolution-fourier-gap.md) · [有限差分推论](../square-coefficient-finite-differences.md)

[SeparatedDigitSums](DecimalBlocks/SeparatedDigitSums.lean) 对有限整数集验证 $|Y+Y|\,|X|\le|X+Y|^2$，并从两个位置区间的精确端点推出跨组选取的两个位置相距至少 $3H/20$、其和落在原窗。它检验[远距离数位对的第 (7) 式](../algebraic-digit-sum-multiplicities.md)中的加法组合步骤。滑动窗口的整体计数和渐近推导采用书面证明。

[IntegerTailSupport](DecimalBlocks/IntegerTailSupport.lean) 验证系数非负区间中正、负整数尾的双向传播、非零尾数与各个系数绝对值之间的有限乘积不等式及比值恒等式。[位置和的表示重数与滑动窗口](../algebraic-digit-sum-multiplicities.md)

[IntervalSumCover](DecimalBlocks/IntervalSumCover.lean) 验证有序区间组的总长度和 $m$ 重和区间之并的基数上界。[EndpointRunSigns](DecimalBlocks/EndpointRunSigns.lean) 从任意无理数的真实十进制数位块出发，证明整块全为 0 或 9 各自等价于对应方向的严格最近整数逼近。[EndpointSamplingPhases](DecimalBlocks/EndpointSamplingPhases.lean) 验证有限符号配对公式、连续输入的指数平滑微分关系及单个同号区间的包络积分。代数卷积的整数尾计数、真实取样的极限和可测轮廓的稳定性为书面证明。[区间覆盖](../algebraic-digit-interval-covers.md) · [相近尺度与长串](../endpoint-nearby-sampling.md) · [平滑常数](../endpoint-critical-smoothing.md)

[EndpointTernaryState](DecimalBlocks/EndpointTernaryState.lean) 从任意实数的真实数位证出最近整数进位，检验端点数字给出的模 3 反色律、三进射线的下标取整及模 11 下两个六元素集合平移后的唯一交点。[EndpointLiftedCuts](DecimalBlocks/EndpointLiftedCuts.lean) 验证相邻素数幂对应的一次父下标缩尺同余。[两种余数的联合对数密度](../endpoint-ray-profiles.md)与[原数上的例外数估计](../endpoint-frobenius-phases.md)有完整书面证明。

[MarkerSpanMajority](DecimalBlocks/MarkerSpanMajority.lean) 验证相邻前缀的严格多数不能更换、单个标记插删造成的失败数及把多个短跨度合成一个长跨度的计数。[CyclicMarkerWeights](DecimalBlocks/CyclicMarkerWeights.lean) 证明一般进制的循环进位求和式、给定循环进位方程时的等号条件，以及正倍数的数字和下界。两次多数推导、外部非零数位定理与渐近结果的衔接见[共同尺度证明](../marker-span-majority-scales.md)。

[MarkerSkipGaps](DecimalBlocks/MarkerSkipGaps.lean) 验证多步间距的平移边界、窗内标记数及覆盖重数。[GapLayerUniform](DecimalBlocks/GapLayerUniform.lean) 验证逐层删除的估计和模 9 的数位截断。[QuadraticGapTemplates](DecimalBlocks/QuadraticGapTemplates.lean) 验证一般二次方程消去平方项的恒等式、正尾回传和高次 3 幂的截断同余。整体四次方根下界仍有书面部分，包括非零位置的区间覆盖及两种大小的公差如何合并。[多步间距证明](../sparse-period-marker-gaps.md) · [一般二次证明](../quadratic-uniform-gap-templates.md)

对固定 $\sqrt2$ 的新下界，[BlockSwitchFrobenius](DecimalBlocks/BlockSwitchFrobenius.lean) 核验有符号截断、有限域 Frobenius、进位代价和二次范数，[BlockSwitchDivision](DecimalBlocks/BlockSwitchDivision.lean) 核验真实长除递推下的商位与变化数、一般跨层幂次归纳和间距变化计数。[SparseRandomApproximations](DecimalBlocks/SparseRandomApproximations.lean) 核验有理数间距、同步编码和实际十六位模板的乘积位。[有界间距证明](../bounded-gap-switches.md)中的跨尺度迭代及[反面模型](../trigger-roth-low-complexity.md)的概率论证有独立书面推导。

另外四个模块分别覆盖[单窗延拓及局部幸存率](DecimalBlocks/TriggerWindowCount.lean)、[熵的二项展开误差](DecimalBlocks/TriggerWindowEntropy.lean)、[十字重叠谱界中的有限算术](DecimalBlocks/TriggerAllOverlap.lean)、[任意进制覆盖判据的有限核心](DecimalBlocks/UniversalDigitTrigger.lean)。一般概率极限及组合渐近见[最短词](../base-all-digit-trigger.md)和[重叠滑窗](../trigger-all-window-entropy.md)。

[变动有理中心的九行与十幂单行](DecimalBlocks/MovingPhaseObstruction.lean)核验九条实际晚尾在指定精度内必有 7、十幂尺度的预定行及其真实数位，并证明所有大尺度内合格指数的显式平方根下界。不同分母的通过率、八相位反例和一般代数次数的证明见[分母专记](../nine-phase-moving-denominators.md)及[八相位构造](../eight-phase-avoidance.md)。

新增模块核验[两频率消元和前缀范数](DecimalBlocks/PellFrequencyLine.lean)、[同一直线上的倍频与带符号编码](DecimalBlocks/RankOnePellFilter.lean)、[典型尺度的素数幂同余](DecimalBlocks/TypicalPellFrequencies.lean)、[二进禁词和分量相位](DecimalBlocks/BinaryForbiddenShortWindows.lean)、[真实四词的进位等式](DecimalBlocks/ExactWordSumCarry.lean)及[有理回返的商字、真实词块与有限仿射置换](DecimalBlocks/RationalPhaseAlphabet.lean)。全尺度渐近、图上相消及回返反例的维数分别见[乘数窗](../polynomial-short-window-law.md)、[有限禁词图](../binary-forbidden-short-windows.md)与[数字集合判据](../rational-phase-alphabets.md)。

本轮纳入[近整分母的带符号数位](DecimalBlocks/PellResonanceDigits.lean)、[短窗路径转移、两种相位估计和相消](DecimalBlocks/ShortWindowAvoidance.lean)、[实际回返间隔的整数取整](DecimalBlocks/AvoidanceGapSampling.lean)、[指定平方目标的高度和误差传递](DecimalBlocks/SpecificSquareTargets.lean)及相关专题的[词平移截短与周期](DecimalBlocks/WordTranslateCores.lean)。对数形式、子空间定理、格上的 Poisson 求和及渐近结论由[研究总览](../OVERVIEW.zh.md)给出书面证明。

从[研究总览](../OVERVIEW.zh.md)可以按数学命题找到证明和开放问题。本页说明每个模块实际核验的步骤及需要另读的书面证明。

这一轮对反面命题的核验包括[34 倍避开集合的几何转移和第 35 倍的带权精确递推](DecimalBlocks/AvoidanceMassRecurrence.lean)、[无相邻 2 词的加权计数](DecimalBlocks/GoldenAvoidance.lean)、[判别式 8 的齐次二次型及 35 个倍数的 60 位证书](DecimalBlocks/QuadraticHeightShadows.lean)、[Pell 进制的取整及真实数位](DecimalBlocks/PellRadixDigits.lean)、[平方相位锁定和相邻截点](DecimalBlocks/BinaryTailPhaseTests.lean)及[三个词匹配的同步与有理点唯一性](DecimalBlocks/WordTranslateLocalization.lean)。一般的浓缩、等分布、完整 Pell 迹展开及词库全局跨度见[研究总览](../OVERVIEW.zh.md)。

使用 Lean 4.19.0、Lake 5.0.0 和 mathlib v4.19.0。全库入口为 [DecimalBlocks.lean](DecimalBlocks.lean)。[研究项目首页](../README.md)给出数学背景。

[WeakCommonSumWindows](DecimalBlocks/WeakCommonSumWindows.lean) 检验晚位置和证明中的短缺色传递、跳边预算与非比例有理方向。[PeriodicColourBases](DecimalBlocks/PeriodicColourBases.lean) 检验反例的模 11 两色证书与严格位置对的构造。[OrderedDigitHits](DecimalBlocks/OrderedDigitHits.lean) 检验有序数位的下降计数及最终无下降的等价条件。[WordDoubleTranslations](DecimalBlocks/WordDoubleTranslations.lean) 检验双表示的有限路径界和截位投影预算。[ShortLagReplicaLaw](DecimalBlocks/ShortLagReplicaLaw.lean) 检验复制退出的误差膨胀、周期计数及强度级数。定量子空间定理的应用、自相似集维数、真实词库的渐近计数和概率极限分别见[位置和](../weak-common-sum-windows.md)、[二元反例](../weak-common-sum-centres.md)、[词库](../word-library-triple-returns.md)、[短滞后](../short-lag-replica-law.md)。

[FixedHSuperlogArithmetic](DecimalBlocks/FixedHSuperlogArithmetic.lean) 检验无跨越整数时的相位表达、任意阶导数与统一导数界。[FixedHSuperlogMoments](DecimalBlocks/FixedHSuperlogMoments.lean) 检验有限复指数多项式的全阶矩传递及 $0<\delta<1/2$ 的指数节省。[FixedHSuperlogCover](DecimalBlocks/FixedHSuperlogCover.lean) 检验导数阶数选择和从前两矩到命中比例的不等式。[FixedHSuperlogStructure](DecimalBlocks/FixedHSuperlogStructure.lean) 检验多行交的区间数递推与短间隔求和。外部 Vinogradov 引理及缩小窗口的完整概率极限采用[书面证明](../fixed-h-superlog-poisson.md)。

[FixedHCriticalPoisson](DecimalBlocks/FixedHCriticalPoisson.lean) 检验可逆 Pell 坐标、一般二次域的双嵌入恒等式、近时排斥及概率生成函数的递推。它还证明了从总单步误差趋零到泊松生成函数极限的分析步骤。[FixedHPoissonScales](DecimalBlocks/FixedHPoissonScales.lean) 检验跨尺度窗口的几何量。[FixedHPhasePatterns](DecimalBlocks/FixedHPhasePatterns.lean) 检验模十幂的单位周期、首尾数字传递与容量上界。[FixedHLateAdvance](DecimalBlocks/FixedHLateAdvance.lean) 检验扭曲高度的权重、共同上界与尺度段计数。[FixedHWordAdvance](DecimalBlocks/FixedHWordAdvance.lean) 检验圆周网覆盖所用的常数和有限计数。连续相位的积分估计、离散尺度传递及外部数论定理的应用见[泊松极限证明](../fixed-h-critical-poisson.md)和[晚起点证明](../fixed-h-late-advance.md)。

[FixedHSimultaneousLift](DecimalBlocks/FixedHSimultaneousLift.lean) 从匹配的实参数与单位的整数坐标推出真实系数、末位和误差，并证明只要每个定长区间都有一个种子，就能为任意有限行数构造共同的相位区间。[FixedHCoeffRotation](DecimalBlocks/FixedHCoeffRotation.lean) 检验每尺度的粗精度见证、同一既约方向的容量和双窗口坐标还原。[FixedHCoeffPatterns](DecimalBlocks/FixedHCoeffPatterns.lean) 检验时间消元与差元素的范数运算。[FixedHCoeffOrbit](DecimalBlocks/FixedHCoeffOrbit.lean) 检验闭包方向涉及的有限算术和坏逼近对照中的估计。用连分数取得种子、用真实十进尺度实现相位、渐近去重及多处子空间定理的调用见[书面证明](../fixed-h-simultaneous-lift.md)和[见证限制](../fixed-h-coefficient-patterns.md)。

[SinglePellLagOrbit](DecimalBlocks/SinglePellLagOrbit.lean) 处理固定滞后的不变闭集与双晚起点的极限。[SinglePellLagAlphabet](DecimalBlocks/SinglePellLagAlphabet.lean) 检验真实平方根前缀与全部四数字字母表的进位证书。[SinglePellSpacing](DecimalBlocks/SinglePellSpacing.lean) 检验二次范数间距、四项方程非退化和局部共轭关系。[WordTripleDispersed](DecimalBlocks/WordTripleDispersed.lean) 处理分散中心的进位和模和计数。[PellReturnDigits](DecimalBlocks/PellReturnDigits.lean) 处理对照构造中任意宽度的减法借位。外部的稠密定理、乘法群方程定理以及对照构造的概率估计见各篇书面证明。

[PellCentreExponents](DecimalBlocks/PellCentreExponents.lean) 检验系数高度与可用指数数目的关系，[PellCentrePackets](DecimalBlocks/PellCentrePackets.lean) 检验两个有理中心清分母的误差和退化行的计数。[SinglePellCoefficient](DecimalBlocks/SinglePellCoefficient.lean) 将任意不带十进尾零的正系数回返传递到全词库大小。

[WordTripleFibres](DecimalBlocks/WordTripleFibres.lean) 从每个滞后的一次近回返推出实际全词库中的单射；[WordTripleSharedNorm](DecimalBlocks/WordTripleSharedNorm.lean) 从共用输入的两个同余消去远端幂；[WordTriplePeriodic](DecimalBlocks/WordTriplePeriodic.lean)、[WordTripleLine](DecimalBlocks/WordTripleLine.lean) 和 [WordTripleOrbit](DecimalBlocks/WordTripleOrbit.lean) 检验周期与轨道计数中的有限消元、直线分类及边数估计。[WordTripleCrop](DecimalBlocks/WordTripleCrop.lean) 处理截短长和后的进位与输入重数。[WordTripleModel](DecimalBlocks/WordTripleModel.lean) 检验标记模型中只能交换加数的组合步骤。渐近子空间定理及概率模型采用对应的书面证明。[当期定理及量词](../word-library-triple-returns.md)

[WordBranchUpper](DecimalBlocks/WordBranchUpper.lean) 检验等距的两对相邻词强制产生的模和冗余。词库倍增比的四步计数已接到实际全词库。[WordSumCore](DecimalBlocks/WordSumCore.lean) 给出平方根首段和在稀疏分离假设下的有限定理；[WordSumCoreCount](DecimalBlocks/WordSumCoreCount.lean) 还原路径终点；[WordLibrarySparseTransfer](DecimalBlocks/WordLibrarySparseTransfer.lean) 验证稀疏整数逼近与窗口的传递及短滞后计数；[WordSumTriples](DecimalBlocks/WordSumTriples.lean) 验证三重表示的输入上界和平方根范数认证；[SparseMarkerDoubling](DecimalBlocks/SparseMarkerDoubling.lean) 验证标记数对照模型中的模和计数。[WordSumLimit](DecimalBlocks/WordSumLimit.lean) 从八项分离证明任意子列上的倍增比极限，覆盖固定平方根及指数 $101/100$。多处子空间定理的应用及一般长度路径的推广使用[书面证明](../word-library-sparse-transfer.md)，标记模型的概率估计见[对照模型](../polynomial-word-doubling-model.md)。

数字 7 的三个平移判据见 [ShiftedSevenCenters](DecimalBlocks/ShiftedSevenCenters.lean)，周期 2 的真实数位自动机与熵上界见 [ShiftedSevenEntropy](DecimalBlocks/ShiftedSevenEntropy.lean)，一般词柱的触边开球见 [ShiftedWordCover](DecimalBlocks/ShiftedWordCover.lean)。[研究专记](../shifted-seven-centers.md)注明其余书面证明。联合词数的有限重数估计、近似有理差和素数模型的形式化步骤分别在 [JointWordSeparation](DecimalBlocks/JointWordSeparation.lean)、[ApproximateAdditiveClusters](DecimalBlocks/ApproximateAdditiveClusters.lean)、[PrimeWindowBicliqueBarrier](DecimalBlocks/PrimeWindowBicliqueBarrier.lean)。

## 并行研究方向的形式化入口

[ShiftedSevenSign](DecimalBlocks/ShiftedSevenSign.lean) 从 $\sqrt2-7/9$ 的真实最近整数距离及一个符号位重建任意长度的实际数位。[ReflectedSevenEntropy](DecimalBlocks/ReflectedSevenEntropy.lean) 核验九种反射相位的进位转移、原中心的路径递推和普通七类中心的根方程性质。[ReflectedSevenOptimal](DecimalBlocks/ReflectedSevenOptimal.lean) 核验小窗口的有理分割点和大窗口的多项式比较。[精确熵门槛的书面证明](../reflected-seven-entropy.md)

[FixedReturnConjunction](DecimalBlocks/FixedReturnConjunction.lean) 验证 7 的两条同步不等式及反射计算。[WordRecurrenceCovariance](DecimalBlocks/WordRecurrenceCovariance.lean) 验证词指标的内逼近与任意有限命中族最终被完整计入。[ShiftedNormPrimePowerRuns](DecimalBlocks/ShiftedNormPrimePowerRuns.lean) 直接将同模根与素数幂的整除转为真实十进位块。[ShiftedNormRoughPart](DecimalBlocks/ShiftedNormRoughPart.lean) 核对共轭误差、模根及高度预算。[PrimeWindowThreePackets](DecimalBlocks/PrimeWindowThreePackets.lean) 与 [PrimeWindowManyPackets](DecimalBlocks/PrimeWindowManyPackets.lean) 分别覆盖三段与固定段数的代数步骤。解析估计、素数分裂密度及 Pell 行的最终计数采用相应笔记的书面证明。

[ShiftedNormSharp497](DecimalBlocks/ShiftedNormSharp497.lean) 检验三项范数在两位非 7 时的上界 497，并确定等号要求两位是 06。真实见证与 18 个值的完整分类见[精确值域](../shifted-seven-three-gcd-spectrum.md)。

[DigitHistogramCovariance](DecimalBlocks/DigitHistogramCovariance.lean) 检验数位相位的真实平移、非对角相消的代数步骤与数值界；[SparseMultiplierSampling](DecimalBlocks/SparseMultiplierSampling.lean) 给出相同词下探针的距离、条件分箱和随机位筛选。[ShiftedNormWordPrimes](DecimalBlocks/ShiftedNormWordPrimes.lean) 包含模 73、137 的数位判据与一般型的消元。[PrimeWindowTwoPackets](DecimalBlocks/PrimeWindowTwoPackets.lean) 检验两段范数的开方、三行相容及二次整数范数；[PrimeProbeOverlap](DecimalBlocks/PrimeProbeOverlap.lean) 验证交叠弧、矩估计的反推和十进制幂位移的有限步骤。

[ShiftedWordRadius](DecimalBlocks/ShiftedWordRadius.lean) 检验触边圆心和、非整数终止点无法周期返回，以及用有限个圆心对计数的上界。三条平移达到的最小半径差有[书面证明](../shifted-word-radii.md)。

素数倍数统计中的短重叠与最小周期、分母排除、矩转移及缺席指标的 Bonferroni 余项见 [MultiplierWordLaws](DecimalBlocks/MultiplierWordLaws.lean)。[ShiftedWordReturnPairs](DecimalBlocks/ShiftedWordReturnPairs.lean) 检验双返回的占用计数与周期拼接算术。[ShiftedSevenNormLcm](DecimalBlocks/ShiftedSevenNormLcm.lean) 给出实际分子与范德蒙德整除、分箱和层数求和；[PrimeWindowShortMantissas](DecimalBlocks/PrimeWindowShortMantissas.lean) 检验短有理代表的消元与实误差不等式。原始外部定理、渐近概率论及完整计数证明见各数学专记。

[研究路线](../research-directions.md)给出各方向的开放问题。以下 11 个模块共 71 个公开定理；全库构建通过，逐项公理输出只涉及 `propext`、`Classical.choice` 和 `Quot.sound`。下表指向各专记所列的数学步骤。跨尺度的子空间定理、近能量的圆周积分和最终渐近计数分别在相应专记中证明。

| 模块 | 对应证明 |
| --- | --- |
| [InversePowerCoverage](DecimalBlocks/InversePowerCoverage.lean) | [真实尾数的逆读、分支区间和有限词覆盖](../entropy-inverse-power-cover.md) |
| [AdditiveClusterExceptions](DecimalBlocks/AdditiveClusterExceptions.lean) | [轨道聚点及加法配置的有限算术](../additive-cluster-exceptions.md) |
| [PrimeWindowTruncatedMoments](DecimalBlocks/PrimeWindowTruncatedMoments.lean) | [同组截断、公共因子、深返回与数列覆盖的容量](../prime-window-truncated-moments.md) |
| [PrimeWindowGlobalProgressions](DecimalBlocks/PrimeWindowGlobalProgressions.lean) | [三行截断后的多项式系数消去](../prime-window-global-progressions.md) |
| [PrimeWindowCrossScalePrimes](DecimalBlocks/PrimeWindowCrossScalePrimes.lean) | [跨尺度平移范数、去除高度比条件](../prime-window-cross-scale-primes.md) |
| [PrimeWindowNormEnergy](DecimalBlocks/PrimeWindowNormEnergy.lean) | [固定阶加法能量与整数频率标记的有限部分](../prime-window-norm-energy.md) |
| [PrimeWindowAlgebraicNormSeparation](DecimalBlocks/PrimeWindowAlgebraicNormSeparation.lean) | [高次整系数型的齐次 Taylor 展开与误差](../prime-window-algebraic-norm-separation.md) |
| [PrimeWindowShiftClusters](DecimalBlocks/PrimeWindowShiftClusters.lean) | [同源尾数的分块与分母代价](../prime-window-shift-clusters.md) |
| [PrimeWindowNormDigitPrecision](DecimalBlocks/PrimeWindowNormDigitPrecision.lean) | [实际范数的三坐标恒等式与权抵消](../prime-window-norm-digit-precision.md) |
| [PrimeWindowPellRampContent](DecimalBlocks/PrimeWindowPellRampContent.lean) | [固定 Pell 系数的同余与有限构造](../prime-window-pell-ramp-content.md) |
| [PrimeWindowFragmentedShadow](DecimalBlocks/PrimeWindowFragmentedShadow.lean) | [分离时间块、近似误差及有限覆盖](../prime-window-fragmented-shadow.md) |

## 十进尾部的逼近分母和 Pell 方向

下面九个模块共有 81 条公开定理。全库构建及逐条公理审计覆盖这些有限步骤。Evertse–Ferretti 区间定理、Bugeaud–Evertse 的定量子空间定理、Bourgain 指数和估计、Stephan 预印本的多权区间定理，以及使用这些输入的渐近计数，均在所链接的书面证明中说明。

| Lean 模块 | 公开定理数 | 数学内容 |
| --- | ---: | --- |
| [PrimeWindowOwnOrientation](DecimalBlocks/PrimeWindowOwnOrientation.lean) | 12 | [素数的平衡方向、公共二进周期、邻行修正](../prime-window-own-orientation.md) |
| [PrimeWindowDualPeriods](DecimalBlocks/PrimeWindowDualPeriods.lean) | 8 | [两次取截距周期及其乘积](../prime-window-dual-periods.md) |
| [PrimeWindowSingleStrideRamp](DecimalBlocks/PrimeWindowSingleStrideRamp.lean) | 6 | [一个步长的标签及斜率](../prime-window-single-stride-ramp.md) |
| [PrimeWindowSubgroupArcs](DecimalBlocks/PrimeWindowSubgroupArcs.lean) | 4 | [合并滞后、非零截距和余弦二阶矩](../prime-window-subgroup-arcs.md) |
| [PrimeWindowOrderSlicing](DecimalBlocks/PrimeWindowOrderSlicing.lean) | 10 | [完整素数幂分块及剩余乘法阶](../prime-window-subgroup-arcs.md) |
| [PrimeWindowSquareShadow](DecimalBlocks/PrimeWindowSquareShadow.lean) | 10 | [模平方整数修正、既约性及孤立性](../prime-window-square-shadow.md) |
| [PrimeWindowRoughShadow](DecimalBlocks/PrimeWindowRoughShadow.lean) | 8 | [小素数禁类和保持判别式的抛物矩阵](../prime-window-rough-shadow.md) |
| [PrimeWindowScaleRidout](DecimalBlocks/PrimeWindowScaleRidout.lean) | 6 | [二次高度、分层和端点 Pell 整数见证](../prime-window-scale-ridout.md) |
| [PrimeWindowIntervalScales](DecimalBlocks/PrimeWindowIntervalScales.lean) | 17 | [局部权与尺度跨度](../prime-window-interval-scales.md)、[相对及加法 Dirichlet 推论](../prime-window-additive-precision.md) |

## 不同私有素数上的交比与非零斜率的素数筛

以下十个模块共 73 条公开定理已随全库构建通过，并逐条运行了 `#print axioms`。实际依赖合计为 `propext`、`Classical.choice` 和 `Quot.sound`。

| Lean 已验证的步骤 | 对应研究证明 |
| --- | --- |
| [公共 Pell 单位的二进阶和四个互素模数（6 条）](DecimalBlocks/PrimeWindowCyclePackets.lean)，[实际顶点、交比单射和范数差（6 条）](DecimalBlocks/PrimeWindowPhysicalGraph.lean) | [早矩形与晚素数的联合计数](../prime-window-cycle-packets.md)及[所有步长的物理图](../prime-window-physical-graph.md)。取早晚子图、范数的高度上界及其渐近合计见手稿。 |
| [两端同指数的有限计数和整数同余（6 条）](DecimalBlocks/PrimeWindowUncoloredSources.lean) | [在原行自己的终点找到真素数簇](../prime-window-uncolored-sources.md)。指数的实窗口估计及参数选择见手稿。 |
| [周期乘积、两个禁根与整数延拓（8 条）](DecimalBlocks/PrimeWindowRampFactors.lean)，[中间项的真实误差、模十单位及时间间距（8 条）](DecimalBlocks/PrimeWindowRampFill.lean)，[双标签整除、逐块与跨块计数（4 条）](DecimalBlocks/PrimeWindowBlockPeriodHeight.lean) | [实际表上的筛](../prime-window-ramp-factors.md)及[跨块总跨度与逐组界](../prime-window-block-period-height.md)。Green–Walker 的大公因子定理、Selberg 平方权、分裂素数乘积及最终渐近估计使用书面证明。 |
| [提升分母的阶、平移网格、标签公因数和（15 条）](DecimalBlocks/PrimeWindowSourceOrder.lean)，[末端精度与逐标签删行（4 条）](DecimalBlocks/PrimeWindowEndpointTrim.lean) | [大阶子表的逐组幂节省，式 (5) 至 (7)](../prime-window-block-period-height.md)。源块的有理分离、渐近参数和共同深返回见手稿。 |
| [主导素因子、幂积的单射及八模数大小界（8 条）](DecimalBlocks/PrimeWindowDominantCycles.lean) | [包含大于平方根的素因子的合数范数](../prime-window-cycle-packets.md)。实际私有素理想的选取与早晚截取见手稿。 |
| [大公因子阈值、von Mangoldt 展开与大素数幂计数（8 条）](DecimalBlocks/PrimeWindowDivisorTail.lean) | [随指数变化的小阶素数的倒数和](../prime-window-order-sieve.md)。Brun–Titchmarsh 不等式、小原始阶素数的估计与无穷多区间的求和使用书面证明。 |

## 原素数行的两个端点、周期分母和标签跨度

全库 `lake build` 通过。下列八个模块共 75 条公开定理已逐条运行 `#print axioms`，依赖合计为 `propext`、`Classical.choice` 和 `Quot.sound`。表中给出形式化步骤与对应的书面论证。

| 已由 Lean 检验的步骤 | 配套证明 |
| --- | --- |
| [跨步长的整除、区间和标签计重（6 条）](DecimalBlocks/PrimeWindowTemplateBridges.lean)和[原父边端点相位、精确截距及既约分母（6 条）](DecimalBlocks/PrimeWindowParentTemplates.lean) | [周期贯穿真实父边](../prime-window-parent-templates.md)及[两个同源端点间的长词](../prime-window-run-sieve-extension.md)。稠密原行对的抽取与块对总数为书面证明。 |
| [同源插值（7 条）](DecimalBlocks/PrimeWindowSourceInterpolation.lean)、[中间网点插值（11 条）](DecimalBlocks/PrimeWindowInteriorInterpolation.lean)和[两端整除及本原相位（8 条）](DecimalBlocks/PrimeWindowNativeGridPhases.lean) | [滞后与时间块各自选择陪集](../prime-window-overlap-sources.md)及[不重叠的数字词](../prime-window-native-grid-phases.md)。插值系数的解析上界与块间抽取在手稿中。 |
| [逐素因子将分母的指数减半取整（10 条）](DecimalBlocks/PrimeWindowHalfDen.lean)、[两次有理分离、标签跨度、单表和全表行数（12 条）](DecimalBlocks/PrimeWindowRampSieve.lean) | [逐标签清单下的周期分支](../prime-window-lagwise-templates.md)及[中间范围的筛及原数推论](../prime-window-ramp-sieve.md)。给定局部删行预算和终点步长唯一性后的全表求和已形式化。局部预算的渐近选择、幂指数和十进前缀实测见手稿。 |
| [有号范数矩、分裂域几何、短弦及双差行列式（15 条）](DecimalBlocks/PrimeWindowSpreadEdges.lean) | [分散素数的两端模型](../prime-window-spread-edges.md)。Ridout 估计、实曲线上的点数与图计数的组合为书面证明。 |

## 公共范数模数、真实单位指数和不同私有素数

全库 `lake build` 通过。以下十四个模块的 110 条公开定理逐条通过 `#print axioms` 核验。其中 3 条不依赖公理，另 107 条合计使用 `propext`、`Classical.choice` 和 `Quot.sound`。表中列出了另以书面证明给出的步骤。

| Lean 已检验的内容 | 完整论证与范围 |
| --- | --- |
| [几何节点零点插值、最小通用分母、两步长消元和整数见证](DecimalBlocks/PrimeWindowPeeledInterpolation.lean)及[相邻差、加权选取、有理数分离、十进制前缀与逐位周期](DecimalBlocks/PrimeWindowPeriodPacking.lean) | [原数上的共用短周期](../prime-window-cross-stride-periods.md)和[跨步长统一乘数](../prime-window-cross-stride-interpolation.md)。从稠密陪集到不同起点的渐近计数及 Ridout 的应用为书面证明。 |
| [任意阶范德蒙德整除、公共模数的三次方及范数为一的提升](DecimalBlocks/PrimeWindowPrimeResidues.lean)；[特征零上的微分方程与根的下降](DecimalBlocks/PrimeWindowPowerRigidity.lean)；[时间排序、截距及消去整个公因子的误差](DecimalBlocks/PrimeWindowDecimalRotation.lean) | [实际范数的同余占用与两种指数的联合预测](../prime-window-prime-residues.md)及[任意陪集逆定理](../prime-window-decimal-quotient-order.md)。模插值的高度、渐近计数和密集陪集推出深返回的组合步骤在手稿中。 |
| [二进最低项、互素因子的分配、双矩消元及无四环的五行计数](DecimalBlocks/PrimeWindowCollinearDifferences.lean)；[任意次数的 Taylor 余项与实包络](DecimalBlocks/PrimeWindowAlgebraicNormArcs.lean) | [同一晚块的五行界](../prime-window-collinear-differences.md)和[一般代数次数](../prime-window-algebraic-norm-arcs.md)。Ridout 定理及消元后的高度比较为书面证明。 |
| [隐式有限域曲线的交点数与整数层](DecimalBlocks/PrimeWindowBeattyCurves.lean)；[Cauchy 矩阵的核与相位](DecimalBlocks/PrimeWindowCauchyPhases.lean) | [单位指数的曲线计数](../prime-window-beatty-curves.md)和[矩形上的倒数相位](../prime-window-cauchy-phases.md)。对数线性形式与模二次曲线小方块定理使用外部文献。 |
| [幂代换的小因子](DecimalBlocks/PrimeWindowPowerFactors.lean)；[一般割线和整多项式的单位值](DecimalBlocks/PrimeWindowRichPowerBranches.lean) | [任意富直线上的可约代换](../prime-window-rich-power-branches.md)使用 Laurent 及 Capelli 定理；[短周期临界线](../prime-window-power-factors.md)还讨论自然 \(q\) 次代换本身。 |
| [模 231](DecimalBlocks/PrimeWindowGapGraph.lean)、[模 357](DecimalBlocks/PrimeWindowGapLift.lean) 的势表和[返回词](DecimalBlocks/PrimeWindowGapTranslations.lean) | [三种滞后的间隙证书](../prime-window-gap-graph.md)。零松弛图的结构与最长路径由[整数枚举](../prime_window_gap_graph.py)另行检查。 |

## 归一化平衡角、共端范数和有界次数曲线

全库构建通过。下列七个新模块共 62 条公开定理均逐条运行了 `#print axioms`，用到的公理合计为 `propext`、`Classical.choice`、`Quot.sound`。

| 已由 Lean 检验的步骤 | 书面证明与外部输入 |
| --- | --- |
| [归一化角、精确分母最大公因数、Farey 间距、临界整数三点共线](DecimalBlocks/PrimeWindowNormalizedPhase.lean) | [共同角中心、覆盖计数与小截距直线](../prime-window-normalized-angle.md) |
| [平方后的十进模数、任意项数的二次展开、三点 Vandermonde 消去与短整数多项式](DecimalBlocks/PrimeWindowNormSums.lean) | [带 Ridout 输入的分离定理、近似平面和等差数列计数](../prime-window-norm-sums.md) |
| [平行短弦的实位和有限位端点比较、回移、曲率行列式及倍增](DecimalBlocks/PrimeWindowChordRecovery.lean) | [平方量级的方向与因子、显式三点和四点上限](../prime-window-chord-recovery.md) |
| [两端区间的计数与合数基数下反向同余的指数唯一性](DecimalBlocks/PrimeWindowAlgebraicCurves.lean) | [一般次数曲线定理](../prime-window-algebraic-curves.md)中的 Puiseux 展开、定量子空间定理及全部分支归约采用书面证明。 |
| [真素数差的赋值、归一行列式、理想层分配与平衡单位转换](DecimalBlocks/PrimeWindowStarCharacters.lean) | [各个短弦的独立模数](../prime-window-star-characters.md) |
| [周期模板的精确有限域禁类计数与模七方阵](DecimalBlocks/PrimeWindowRunPrimes.lean) | [真素数行的多点筛](../prime-window-run-primes.md) |
| [周期分子的既约性、固定二次型与筛禁类、频率间隔、判别式](DecimalBlocks/PrimeWindowDeepScales.lean) | [跨尺度对照与绝对正规性的书面论证](../prime-window-deep-scales.md) |

## 同一端点的 Pell 单位与不同私有素数

全库 `lake build` 通过。对以下六个模块的 84 条公开定理逐项执行 `#print axioms`，出现的公理合计为 `propext`、`Classical.choice`、`Quot.sound`。

| 数学结论 | 形式化的步骤 |
| --- | --- |
| [选择公共分母可逆的步长](../prime-window-unit-denominators.md) | [共用范数与坏步长的并集](DecimalBlocks/PrimeWindowUnitDenominators.lean)证明半单位乘法、模 3 非零、格的传递、几何和为零时的素域模阶判据，以及不同导子类型共同剔除步长的有限计数。另核对四点插值和 Bézout 整除。 |
| [公共与私有三个素数的阈值](../prime-window-endpoint-height.md) | [确切分式的系数格](DecimalBlocks/PrimeWindowEndpointHeight.lean)给出双向参数化，证明公共平方因子与私有乘积的整除、有理根的整数分解、两个不同点处的消去及有限盒碰撞。 |
| [确切最低高度与整数进制](../prime-window-exact-height-ridout.md) | [半单位与局部乘积](DecimalBlocks/PrimeWindowHeightRidout.lean)核验十进制除二公式、一般二次单位的奇偶分解、局部线性因子的行列式和归一化后的实乘积估计。 |
| [深周期段](../prime-window-endpoint-labels.md)、[前缀在私有域中的有理根](../prime-window-endpoint-sieve.md)、[负范数间的二次剩余符号](../prime-window-endpoint-symbols.md) | [同端立方、周期拼接与互素几何和](DecimalBlocks/PrimeWindowEndpointLabels.lean)、[多项式私有根的提升](DecimalBlocks/PrimeWindowEndpointSieve.lean)以及[Jacobi 符号与二元矩阵秩](DecimalBlocks/PrimeWindowEndpointSymbols.lean)。 |

共同分母构造的 Dirichlet 选取、Ridout 与子空间定理的应用、最小公倍数的渐近量级和真实行的渐近求和，均在表中的书面证明中给出。[有限尺度整数复算](../prime_window_shared_norms.py)

## 素数范数的短窗口、周期与最短间距

此前已运行全库 `lake build`，并对下列十二个模块的 89 条公开定理逐条运行 `#print axioms`。所有结果合计只依赖 `propext`、`Classical.choice`、`Quot.sound`。正文还用到取整的对数线性形式下界、素理想密度、覆盖区间的计数和渐近求和，这些推导的核验范围如下。

| 主题 | Lean 已检查的部分 | 书面证明 |
| --- | --- | --- |
| 公、私两处的单位阶与共同返回 | [私有指数盒、素数桶、原行汇总](DecimalBlocks/PrimeWindowPrivateUnitOrder.lean)及[共同返回和公模余类的精确间距](DecimalBlocks/PrimeWindowCommonReturn.lean) | [共同返回次数的全组估计和私有素数的等差类](../unit-window-common-return.md) |
| 分母因子与公共模数精度 | [因子、模数合并、私有模的单射及分桶](DecimalBlocks/PrimeWindowCommonKernel.lean)及[逐位恢复、基数相等和四因子恒等式](DecimalBlocks/PrimeWindowCommonResolution.lean) | [矩分组与小核计数](../prime-window-common-kernel.md)及[从有界系数多项式的零点重数到分离深度](../prime-window-common-resolution.md) |
| 指数与最大导子 | [相位分离、唯一例外、最大导子的 Bézout 证明、同端生成元差及范数判别式](DecimalBlocks/PrimeWindowTemplateIndices.lean) | [对数下界、跨尺度取整、逐标签计费和局部根数](../prime-window-template-indices.md) |
| 整组短间距 | [紧步递推、有限状态势函数与三个模数下的极值回路](DecimalBlocks/PrimeWindowTightChains.lean) | [实际原行的状态、分块及次项系数](../prime-window-tight-chains.md) |
| 重复的间距与修正词 | [周期平移多项式、单位根、有限域遍历、有限步行和部分和](DecimalBlocks/PrimeWindowPeriodicGaps.lean) | [Perucca 定理的应用、重叠片段计数、低复杂度及素数符号分布](../prime-window-periodic-gaps.md) |
| 周期模板的幂次估计 | [联合端点与矩估计](DecimalBlocks/PrimeWindowTemplateDifferences.lean)及[逐行轨道](DecimalBlocks/PrimeWindowTemplateOrbits.lean) | [整模板的约分、有限乘积计数、Bourgain 的任意模数估计](../prime-window-template-differences.md) |
| 短周期与短差 | [模板筛与对照构造的有限步骤](DecimalBlocks/PrimeWindowTemplateFourier.lean)、[机械词模逆及望远镜](DecimalBlocks/PrimeWindowMechanical.lean)、[短差的高度估计步骤](DecimalBlocks/PrimeWindowShortSideHeights.lean) | [实际素数筛](../prime-window-template-fourier.md)、[读出真实数位](../prime-window-mechanical.md)、[变化二次域的高度界](../prime-window-short-side-heights.md) |

## 多移位选步中的形式化边界

[many_shift_bound](DecimalBlocks/PrimeStrideMoments.lean) 从各行整数误差、互异节点和有限整数箱的基数不等式导出终端估计，对自由实相位 $x$ 一致。非零短整数关系和范德蒙德矩阵检测由 [PrimeStrideMomentBox](DecimalBlocks/PrimeStrideMomentBox.lean) 证明。[PrimeStrideCluster](DecimalBlocks/PrimeStrideCluster.lean) 还独立验证三个移位的显式界、整数平移与标量分母间距。[短标签的组合数与范数差分](DecimalBlocks/PrimeWindowShortLabels.lean)、[双素数局部筛](DecimalBlocks/PrimeWindowBandwidth.lean) 和[端点图恒等式](DecimalBlocks/PrimeWindowIncidence.lean) 是对应书面推导中独立核验的步骤。[UniformDiophantineTuple](DecimalBlocks/UniformDiophantineTuple.lean) 从对偶丢番图下界导出多维一致选移位的完整量词及尺度指数。Maynard 的区间素数簇定理为文献输入，全部真实素数命中的组平均幂次节省仍未证明。[论文输入及计数后果](../prime-stride-interpolation.md)

[联合模阶](DecimalBlocks/PrimeWindowJointPeriods.lean)检验按较大阶为步长对定向后的约数计数、短差重数预算与联合指数在短块内的唯一性。[跨步长](DecimalBlocks/PrimeWindowCrossStride.lean)检验同一商标签的选取、固定步长对和真实时间平移。[短差平方类](DecimalBlocks/PrimeWindowShortSquareclasses.lean)及[有理游程](DecimalBlocks/PrimeWindowRationalRuns.lean)核验相应的算术步骤；密度反设、同步矩形、素数计数与渐近量词的完整推导见[研究笔记](../prime-window-joint-periods.md)。[多维元组的代数下界构造](DecimalBlocks/AlgebraicTupleObstruction.lean)是另一条支线的有限代数部分。

[四环计数](DecimalBlocks/PrimeWindowSquares.lean)按两个不同的左点及其两个不同的共同右邻居计真实矩形。[近邻滞后的标签比例](DecimalBlocks/PrimeWindowLagRatios.lean)证明近吻合时的整数行列式消失及四角的差值关系。[矩形相位间距](DecimalBlocks/PrimeWindowRectangleGap.lean)证明从四角误差推出两个周期有理数不同、分母的最小公倍数下界，以及右下角分子的末位同余。[近邻模阶计数的书面推导](../prime-window-near-periods.md)

本次全库构建通过，对上列新增或接入的八个模块共 52 条公开定理逐项运行了 `#print axioms`，所列公理合计只有 `propext`、`Classical.choice`、`Quot.sound`。其中七个主线模块共 49 条定理，另三条属于多维元组支线。渐近上界 $N^{15/16+o(1)}$、$N^{31/32+o(1)}$ 使用有限计数定理和书面给出的比例分层、求和及归一化。

## 已检查的数学命题

Pell 单位指数短窗口及同时数位尾部的十一个模块已接入全库。对其中 107 条公开定理逐项执行了 `#print axioms`，仅出现 `propext`、`Classical.choice` 和 `Quot.sound`。完整渐近界及其外部定理见[数学报告](../pell-unit-windows.md)。Lean 已检验以下部分。

- [UnitWindowAgreement](DecimalBlocks/UnitWindowAgreement.lean) 与 [UnitWindowSieve](DecimalBlocks/UnitWindowSieve.lean) 证明加权吻合上界、层的预算、非零行列式及多项式的有限纤维界。
- [UnitWindowCommon](DecimalBlocks/UnitWindowCommon.lean) 与 [UnitWindowGeometry](DecimalBlocks/UnitWindowGeometry.lean) 处理条带内的整数投影、整除、实嵌入、角度的分式变换以及乘积恒等式的排除。
- [UnitWindowLifts](DecimalBlocks/UnitWindowLifts.lean) 的 `terminal_pair` 对任意依赖真实分子和分母的标记，证明两个祖先位置同时被占据与终端 $y=1$ 的双向等价。素范数与误差下界均可作为这样的标记。
- [UnitWindowLattice](DecimalBlocks/UnitWindowLattice.lean) 处理祖先格的整数基、局部行约化、不同滞后的深层分离和限制到实际素理想时的系数条件。
- [UnitWindowResolution](DecimalBlocks/UnitWindowResolution.lean) 与 [UnitWindowJointSieve](DecimalBlocks/UnitWindowJointSieve.lean) 处理平衡窗口、孤立的相邻位置、有限三行权重不等式，以及扰动范数的整除和临界盒。
- [UnitWindowPrimeExample](DecimalBlocks/UnitWindowPrimeExample.lean) 给单滞后实例的 64 位十进制素数范数提供 Lucas–Pratt 证书，并从精确算术验证误差、既约性及单位指数 44。该实例的尺度没有候选步长组。
- [UnitWindowPrimePhase](DecimalBlocks/UnitWindowPrimePhase.lean) 证明实相位的对数误差、单位平移、两种端点分离以及实嵌入间距。`exact_strip_iff` 对任意依赖分子和分母的标记证明两个实嵌入的窗口与指定整数分母的双向等价；同模块还检验有限傅里叶核两端误差和高频调制下的误差。[素数相位的算术含义](../unit-window-prime-phase.md)
- [AlgebraicTailVectors](DecimalBlocks/AlgebraicTailVectors.lean) 的 `constant_of_shear` 证明有理多项式沿独立实方向的形式平移不变只能给常数，这一步在[同时数位尾部定理](../algebraic-tail-vectors.md)中用于排除降次归纳的最后一种例外。

Corvaja–Zannier 的 gcd 估计、子空间定理、数域素元定理及其渐近应用在数学报告中有书面论证。总体的组平均目标仍开放。

本轮对私有大素因子检验了以下步骤。真实渐近定理的完整假设和使用的解析数论定理见[组平均报告](../private-prime-norms.md)。

- 在给定乘法阶和范数大小下计数、模平方根整除、跨尺度筛选与奇阶容斥。[PrivatePrimeGraphs](DecimalBlocks/PrivatePrimeGraphs.lean)
- Pell 单位的两实嵌入、带精确余项的有限展开、余因子的方向变换及有限主项的分离。[PrivatePrimeQuadratic](DecimalBlocks/PrivatePrimeQuadratic.lean)
- 大因子的周期近似所需的范数恒等式、局部乘积的代数预算、晚段截止不等式、五维有理关系的排除；变动二次根时整型的判别式和核向量。[PrivatePrimeDigits](DecimalBlocks/PrivatePrimeDigits.lean)
- 第二坐标的十进制导子提升、归一化系数的可逆性和从初始层到任意高层的归纳。[PrivatePrimeSieve](DecimalBlocks/PrivatePrimeSieve.lean)
- 对真实的 $k=4,i=126,d=q=43$，从整数平方比较核验实际命中、前后两位失配、分数既约以及绝对范数有真因子 68767。[PrivatePrimeExample](DecimalBlocks/PrivatePrimeExample.lean)

上述五个模块均由全库入口导入。2026-11-29 的全库构建通过；逐一定理检查了 33 个公开声明的公理依赖，合计仅有 Lean/mathlib 通常使用的 `propext`、`Classical.choice`、`Quot.sound`。

| 范围 | Lean 定理和内容 |
|---|---|
| $\sqrt2$ 本身 | `sqrt_two_recurrentWords k` 证明，对每个 $k$，有至少 $k+1$ 个不同的 $k$ 位串各出现无穷多次。更一般的 `recurrentWords_lower` 适用于每个非负无理实数。采用真实小数位构造长度固定的函数，单词的前导零被保留。[RecurrentWords](DecimalBlocks/RecurrentWords.lean) |
| 十个单数字的精确阈值 | `single_digit_table d M` 证明 `UniformBlockBound 10 1 d M` 当且仅当表中第 $d$ 个值不超过 $M$。`single_digit_table_isLeast` 将同一结果写成最小值命题。上界用四位窗的覆盖、重叠与有向图；下界构造实际的正无理数并证明其整数倍每一位都避开目标。有限证书用内核归约和算术证明核验。[表定理](DecimalBlocks/DigitTable.lean) · [窗口上界](DecimalBlocks/WindowCriterion.lean) · [无理数下界](DecimalBlocks/DigitLowerBounds.lean) · [7 的显式反例](DecimalBlocks/LowerReal.lean) |
| 任意进制与字长 | `radixBlock_mul_eq_iff_tail` 将实际数字串对应到单位区间的半开子区间。`uniformBlockBound_complement_iff` 证明逐位取补数保持每一个可用的倍数上界，进而保持最小界。[RealDigits](DecimalBlocks/RealDigits.lean) · [Complement](DecimalBlocks/Complement.lean) |
| 每个指定词的统一下界 | `uniform_word_lower` 对一切 $k\ge1$ 证明 $10^k/(6k)<M(w)$（除法在 Lean 里向下取整）。`exists_avoider_of_cell_count` 直接构造具有规避性质的真实无理数。证明包含区间计数、循环移位和由逐块选择实现真实无理小数。[UniformLower](DecimalBlocks/UniformLower.lean) · [纸面证明](../uniform-lower.md) |
| 任意十进制词的存在性 | `UniformExistence.exists_uniform_bound` 给出对所有无理输入都适用的 $M$；其显式构造给出 $B(100B!+1)$，$B=10^k$。`uniformBlockBound_twenty` 用有理逼近及十倍轨道回退给出 $20B$。`uniformBlockBound_eleven` 进一步利用单侧误差，验证文献中的 $11B-1$ 上界。[UniformExistence](DecimalBlocks/UniformExistence.lean) · [LinearOrbit](DecimalBlocks/LinearOrbit.lean) · [SharpUpper](DecimalBlocks/SharpUpper.lean) |
| 任意选词的指数增长率 | `wordThreshold_isLeast` 定义和验证真正的最小值。`wordThreshold_root_limit` 允许任意选择 $w_k$，证明 $M(w_k)^{1/k}\to10$。它把已经核验的上下界与极限夹逼合成同一个内核定理。[ThresholdGrowth](DecimalBlocks/ThresholdGrowth.lean) |
| 由词本身决定的下界 | `word_core_lower` 取原词与补词各自删除首尾零后的整数，二者的最大值给出阈值下界。`repeated_nines_lower` 和 `repeated_zeros_lower` 对任意 $k$ 给出 $8(10^k-1)$ 的下界。[WordLower](DecimalBlocks/WordLower.lean) · [RepeatedNines](DecimalBlocks/RepeatedNines.lean) |
| 任意十进制词的图上界 | `forcedWord_of_intervalGraph` 接受安全无理点的覆盖、符合实数十倍移位的边，以及每个强连通分量内的确定性，从而给出一个固定倍数，在任意远的位置都有命中。底层证明包括最终周期的小数代表有理数。[ForcingCriterion](DecimalBlocks/ForcingCriterion.lean) · [FiniteGraph](DecimalBlocks/FiniteGraph.lean) · [AperiodicReal](DecimalBlocks/AperiodicReal.lean) |
| 任意十进制词的下界构造 | `irrational_avoider_of_two_return_lengths` 从两条安全的完整逆向回路构造实数上的无理反例，允许两条回路长度不同。`irrational_avoider_of_two_decimal_words` 将等长情形具体化为两个十进制整数块和可核查的中间位置条件。`irrational_avoider_of_branching_interval_walks` 进一步把实际区间的覆盖不等式与不同首边的返回路径组合成无理反例。[Branching](DecimalBlocks/Branching.lean) · [MarkovReturns](DecimalBlocks/MarkovReturns.lean) |
| 固定原数的频率判据 | `telescope_power_bound` 给出 $\lvert S_{10^jh}(N)-S_h(N)\rvert\le 2j/N$。`positive_density_of_primitive` 由已验证的三角多项式逐点下界及各个不被 10 整除的相关频率的消去，推出正下密度。`cylinderHit_iff_block` 对应实际数位计数。`cosine_minorant` 验证小函数的符号及界。[Fourier](DecimalBlocks/Fourier.lean) |

`UniformBlockBound b k v M` 的量词是：对每个无理实数 $x$，存在 $1\le m\le M$，使得对每个 $N$，都有 $n\ge N$ 在 $mx$ 的第 $n+1$ 位开始读到值为 $v$ 的 $k$ 位串。整数平移保持小数部分，因此这个表述与限制到正无理数等价。位数 $k$ 作为参数单独保留。

## 单个实数与代数无理数的全词复现

- 在真实十进制窗口上检验有理周期点的平移归约、对所有代数无理数成立的两个命题等价、以及 $7/9$ 对应的 $1/45$ 命中半径。[PeriodicTargets](DecimalBlocks/PeriodicTargets.lean)
- 对所有实数，检验十倍轨道的稠密性与全词复现等价，以及全词复现在乘非零有理数并加有理数的变换下双向保持。[AffineRichness](DecimalBlocks/AffineRichness.lean)
- 检验固定前缀的复杂度代价、词复杂度熵的存在性、反复词数量界，以及全词复现当且仅当熵为 $\log 10$。[SingleOrbitLanguage](DecimalBlocks/SingleOrbitLanguage.lean)
- 以首次重复位置的渐近性质为显式输入，检验长度 $n$ 的窗口之间最小汉明距离趋于无穷。输入来自 Bugeaud–Kim 定理 10.4，论文中的子空间定理没有随项目重编。[HammingSeparation](DecimalBlocks/HammingSeparation.lean) · [证明和文献边界](../algebraic-disjunctivity.md)

## 二次性与十进制词熵

- 对完全既约的孤立命中，`three_rows_repeat_slope` 检查同一平方类的三行中有两行斜率相等，`forbidden_negative_jacobi` 核验公步长的负核排除条件。`fixed_lag_sidon` 由有限估值与大小条件恢复固定滞后的一对时间。`gap_budget`、`cancellation_height` 核验加权范数线性化、平方误差和以 Ridout 分母界为输入的消去估计。`two_large_rows` 从本原 Pell 范数和行列式分离条件证明同一大素数幂至多容纳两行，`block_prime_pool` 将两条分支与其余分层的有限加权柯西合并。`unmatched_neighbors` 核验极大匹配后剩余的邻居范围，`select_stride` 核验从逐块总预算中选出同一个公步长。`rectangle_moments`、`affine_of_two_minors` 和 `conjugate_denominator` 核验时间四环计数和交比的代数限制。引用的定量子空间定理、解析素数估计、图上实际行的装配及最后渐近推论见书面证明。[平方类](DecimalBlocks/LocalNormPrimes.lean) · [范数乘积](DecimalBlocks/LocalNormDeterminants.lean) · [线性化与素数匹配](DecimalBlocks/LocalNormSeparation.lean) · [四点交比](DecimalBlocks/LocalNormIsolated.lean) · [素因子数与组平均](../local-norm-pools.md) · [复算](../local-norm-lcm.md)
- 素数公步长的形式证明包括规范游程的行列式、素数幂层的加权交集打包与按时间分块求和、既约范数的平方根同余以及导出最小公倍数下界的有限柯西估计、Ridout 假设到范数大小的推论，以及 Pell 单位的局部估值。[交集与分块](DecimalBlocks/PrimeStrideOverlap.lean) · [范数根与交叉行列式](DecimalBlocks/PrimeStrideNormOverlap.lean) · [Ridout 推论](DecimalBlocks/PrimeStrideRidout.lean) · [Pell 单位](DecimalBlocks/PrimeStrideArithmetic.lean)
- 素数筛的有限引理检验了非零共振间距、按长度分离游程、前后延伸和孤立命中的间距。大筛的渐近应用、Yu 的外部定理、密度一推论和反例的测度构造见书面证明。[素数共振](DecimalBlocks/PrimeStrideSpectrum.lean) · [短原始命中](DecimalBlocks/PrimeStridePrimitive.lean) · [孤立命中](DecimalBlocks/PrimeStrideIsolated.lean) · [研究报告](../prime-strides.md)
- 短滞后研究中的 `label_class`、`label_depth_gain`、`quadratic_budget_of_label` 核验共同有理标签的等差数列结构、深度放大与平方根范数约束。`later_start_gap`、`packed_run_sum`、`two_decimal_grids` 核验游程起点的分离、各长度范围的打包及处理读词边界的两套平移。[共同标签](DecimalBlocks/ShortLagSieve.lean) · [算术与游程](DecimalBlocks/PellLagSlopes.lean)
- `short_lag_sampling`、`sampled_eq_lag_sum` 核验以任意偏移集控制全体短滞后及右侧带重数的滞后求和。`common_starts`、`hit_of_same_block` 核验浅层反例中的交集及相同窗产生的实际命中。三平方前缀引理、定量子空间定理在此的渐近应用、矩估计和超越数的构造采用书面证明。[采样](DecimalBlocks/ShortLagSampling.lean) · [浅段构造中的有限引理](DecimalBlocks/ShortLagShallow.lean) · [总报告](../short-lags.md)

- 真实短弧点对的幂次目标有两个已形式化的归约。`decimal_count_transfer` 给出 $C_k(x)\le(4m+1)C_k(mx)$，`decimal_collision_count_from_lags` 将 $C_k(x)$ 控制在正下标差 $d<H$ 的严格半径 $10^{-k}$ 命中数之和内。`two_prime_hits` 检验两个不同小素数乘数同时命中时更窄的原相位半径。[乘数与圆周分箱](DecimalBlocks/PellCollisionTransfer.lean) · [下标差与原轨道](DecimalBlocks/PellShortLagTransfer.lean) · [小分母行列式](DecimalBlocks/PellFareyMultipliers.lean)
- `pairs_bound` 在真圆周上通过稠密行限制固定点附近的碰撞，`aperiodic_pairs_bound` 给出无短周期词的总贡献上界。`frequency_gcd_decay` 给出两对指数端点决定的公因子衰减。调用子空间定理的渐近结果、Fourier 均值与方差以及有界部分商反例的测度构造采用书面证明。[稠密行](DecimalBlocks/PellLagCounts.lean) · [无短周期词](DecimalBlocks/PellCollisionInverse.lean) · [公因子](DecimalBlocks/PellModularCounts.lean) · [各证明的适用范围](../pell-short-arcs.md)

- `AffineEntropy.sqrt_two_translate` 和 `translated_square_entropy` 检验平移数、原数与平移数的平方之间的熵等式。`seven_of_translate_entropy` 把平移数的 $\log 9$ 熵条件直接接到 $\sqrt2$ 的实际数位。[仿射比较](DecimalBlocks/AffineEntropy.lean)
- `QuadraticEntropy.equal_blocks_pell` 从两个相同的真实窗推出负 Pell 解给出的线性剩余界和平方同余。`word_collision_bound` 给出词数与碰撞数的有限计数不等式。`shifted_floor_of_squares` 验证前缀计算所用平方证书的数学原理。`entropy_of_pell_saving` 进一步将无穷多个尺度上的幂次节省转化为真实平移平方根的渐近熵下界。[二次算术](DecimalBlocks/QuadraticEntropy.lean) · [渐近熵推论](DecimalBlocks/PellEntropyRate.lean)
- `PellStability.pell_integer_hit_iff` 在显式分母范围内检验所有严格格点命中的等价性。`seven_frequency_pell` 和 `collision_hit_count` 将同一碰撞计数分别接到原数的 7 次数、平移数进入 $1/45$ 的次数。`returns_of_endpoint_saving` 检验临界指数上由常数节省推出无限命中。[模数稳定性](DecimalBlocks/PellStability.lean) · [原数的 7](DecimalBlocks/PellSevenEndpoint.lean) · [平移数回访](DecimalBlocks/PellReturnEndpoint.lean)
- `MultiplierEntropy.entropy_from_coverage` 从一组整数倍数的实际词数导出原数的渐近词熵下界。`EntropyTools.matching_layers_align` 检验零熵对照构造的层标记同步；该构造的丢番图逼近输入和无限层的综合证明见纸面推导。[多轨道覆盖](DecimalBlocks/MultiplierEntropy.lean) · [窗口分离](DecimalBlocks/EntropyTools.lean) · [对照构造](../entropy-tools.md)

## 十倍轨道到最近整数的距离

- 对 $\beta=\sqrt2-7/9$，直接用整数 $k$ 满足 $|10^n\beta-k|<9/20$ 定义一次命中。`shifted_quadratic_hit_lower` 证明对每个自然数 $N$，从第 0 步至第 $N$ 步有至少 $(\sqrt N-33)/66$ 次命中。证明包括最近整数舍入、真实轨道的进位和二次多项式估计。[真实轨道定理](DecimalBlocks/ShiftedQuadraticReturns.lean) · [带符号的二次计数](DecimalBlocks/SignedReturnBudget.lean)
- `stages_force_early_repeats` 从 Thue–Morse 词的逐级分块推出重复窗。在无穷多个长度 $h$ 上，前 $36h$ 位已含两个相同的 $h$ 位窗。另两个引理检验单段长度的控制和多段不等式的迭代。对全体代数无理数的严格临界半径结论还调用 Glendinning–Sidorov 的分块引理和 Bugeaud–Kim 的首次重复定理，这两处引用在纸面证明中。[组合引理](DecimalBlocks/CriticalStages.lean) · [完整推导](../supercritical-returns.md)
- `integer_hits` 从单个实数的词复杂度熵严格超过 $\log(5+\sqrt{21})$ 推出无穷多次严格进入 $1/45$ 半径。`grid_perron_gap` 检验一般格点半径的特征值方程所推出的熵亏损。平移代数整数在随动半径下的次数估计见独立的纸面证明。[熵判据](DecimalBlocks/ReturnEntropy.lean) · [各半径的证明范围](../quadratic-integer-returns.md)

## 34 倍的例外以及阶乘级数

- `ThirtyFour.sqrt_two_twos_count` 把实际数位接入平方等式。`ThirtyFour.sqrt_two_sevens_eventually` 证明，若前 34 个倍数各自只含有限个 7，则对每个实数 $c<\sqrt{18}$ 和所有充分大的 $N$，第 35 至第 39 个倍数各自在前 $N$ 位含有至少 $c\sqrt N$ 个 7。`ThirtyFour.sqrt_two_sevens_additive` 进一步给出前缀计数的下界 $\sqrt{18N}-C$，其中 $C$ 对所有 $N$ 及这五个倍数通用。[真实数位与进位](DecimalBlocks/ThirtyFourCarry.lean) · [五个倍数的计数](DecimalBlocks/ThirtyFourCounts.lean)
- `ThirtyFour.sqrt_two_no_multiplier_seven_iff` 对 $\sqrt2$ 实际的小数位给出尾部只用 0、2 且没有 22 的双向刻画。`ThirtyFour.synchronized_sevens` 由同一假设确定了前 49 个倍数的所有足够靠后的 7。[等价刻画](DecimalBlocks/ThirtyFour.lean) · [同步定理](DecimalBlocks/ThirtyFourMultiples.lean)
- `SparseCarry.sparse_root_budget` 由二次根方程构造非负卷积的正整数进位，给出尾部前缀的计数下界。`root_support_cover` 用连续零系数窗口的进位代价给出位置和集的有限覆盖不等式。两平方和集合零密度的外部定理以及 $\sqrt{72/\pi}$ 的积分改进在纸面证明中使用。[实数进位](DecimalBlocks/SparseCarryReal.lean) · [窗口计数](DecimalBlocks/CarryCoverage.lean) · [渐近下界引理](DecimalBlocks/CarryAsymptotics.lean)
- 尾数宽度模块从实际小数证明 $10/99$ 的上界、两尾差超过 $1/10$ 时的数字块证据，以及给定数字块对时的定量逆推。Bugeaud–Dubickas 对代数无理数的轨道宽度定理在研究笔记中引用。[OrbitWidthObstruction](DecimalBlocks/OrbitWidthObstruction.lean)
- `factorialWitness_liouville` 与 `factorialWitness_transcendental` 对精确实数 $2\sum_{j\ge3}10^{-j!}$ 分别证明刘维尔性与超越性，包含起始下标与因子 2。[FactorialWitness](DecimalBlocks/FactorialWitness.lean)

## 乘数区间、相邻零和连分数

`AdjacentSums.sqrt_two_adjacent_budget` 与 `sqrt_two_adjacent_sums` 无条件地计数 $\sqrt2$ 的相邻数位和异于 2 的起点，给出有限不等式及 $\sqrt N/3-1$ 的显式下界。[相邻数位和](DecimalBlocks/AdjacentSums.lean)

`ThirtyFour.sqrt_two_34_iff_unbounded_escape` 表明，将许可集合换为 $00,02,20$ 后，区间外的窗口数量无界恰好等价于前 34 倍中有一个反复出现 7。[34 倍的等价检验](DecimalBlocks/EscapePairs.lean)

`exceptional_word_lower` 将每个有限长度的避词串放入两个保护段之间，再用实际无理小数与整数乘数实现这些串，得到任意十进制词的相应下界。[一般词的乘数构造](DecimalBlocks/ExceptionalWordLower.lean)

关于乘数区间，`exceptional_avoiding_windows` 用允许重叠的实际词定义验证上界 $11A_w(r)$。`exceptional_digit_windows` 对每个数字验证 $11\cdot9^r$，`exceptional_block_density_zero` 验证例外比例对无理数及区间起点一致趋零。`exceptional_digit_lower` 验证对每种数字和每一尺度都有正无理数给出 $9^r-1$ 个完全避开它的正乘数。[上界](DecimalBlocks/ExceptionalWindows.lean) · [下界](DecimalBlocks/ExceptionalLower.lean)

`ThirtyFour.ZeroPairs.sqrt_two_zero_pairs` 和 `sqrt_two_twos_upper` 从真实的 34 倍假设推出尾部 00 的数量下界和数字 2 的数量上界。`BadTail.approximant_bounded` 与 `approximant_column` 检查显式坏逼近例子的每个有限连分数截断。无穷极限的逼近常数与 Hausdorff 维数在研究笔记中推导。[平方等式](DecimalBlocks/ZeroPairBudget.lean) · [连分数](DecimalBlocks/BadTailFolding.lean)

`PowerMultipliers.irrational_avoids_first_26` 给出真实的正无理数，其前 26 个幂倍 $2^j x$ 从未出现 7。`finite_strip_of_isolation` 形式化了得到统一指数窗口上界的紧性步骤。一般存在性证明所用的 Furstenberg 闭集定理引用原论文。[幂倍证明](DecimalBlocks/PowerMultipliers.lean)

## 两位表如何核验

[CheckThresholds.lean](CheckThresholds.lean) 是一个独立的可执行程序。它用任意精度自然数表示有理端点，将禁止区间排序求并，按端点的十倍映射细分安全区间，然后用 Lean 标准库里的强连通分量算法检查每个分量的内部后继。每一条边也检查了整个目标区间被像覆盖。输入 [CSV](../two-digit-thresholds.csv) 的 100 行后，程序对每个 $w$ 都重建 $M(w)-1$ 和 $M(w)$ 两张图，核对区间数、含环分量数、分支分量数，以及分支数是否由正变零。

本机以解释模式和原生模式各完整运行过 200 张图。将副本中 01 的候选阈值从 392 提高到 393，程序报告不一致。完整两位表的依据是[区间图的双向数学证明](../general-blocks.md)和两套实现的精确计算。将这些具体计算接到内核中的实数定理并逐行导出 100 个 `IsLeast`，是仍待完成的一步。三位样例已用 C++ 在每个候选值的两侧复算。

[位置与计数界](../general-position.md)中的 Ridout、Bugeaud–Evertse 推论，以及[一般傅里叶判据](../general-fourier.md)里特定正弦系数的闭式常数和锐性反例，有纸面推导。它们尚未全部移植到 Lean。关于 $\sqrt2$ 的指数平均是否消去仍是额外的数学假设。

## $9^r$ 尺度的例外乘数

- `RatioWitness.nonshift_ratio_little_o` 对每个固定的非 10 幂正整数 $c$ 证明同时例外的 $m,cm$ 在任意区间上满足一致小 $o$ 界。`nonshift_limit_little_o` 将无理聚点对转化为全部例外乘数的小 $o$ 界。[主定理](DecimalBlocks/MultiplierRatios.lean) · [无 7 的整数见证](DecimalBlocks/RatioWitness.lean) · [实数乘法](DecimalBlocks/RatioCylinder.lean) · [避词计数](DecimalBlocks/ExtraForbiddenWord.lean)
- `TwoMarkers.doubled_exceptional_little_o` 用两倍时的精确进位及递推证明指数 $4+\sqrt{17}$。`exceptional_two_markers` 将两个夹零标记转化为整数乘数的后缀限制。[实数两倍](DecimalBlocks/DoubledExceptions.lean) · [词数递推](DecimalBlocks/DoubleDigitWords.lean) · [双标记](DecimalBlocks/TwoPulseCriterion.lean)
- `sqrt_two_digit_window` 与 `sqrt_two_word_window` 证明从给定 $N$ 起能在 $2N+r$ 之前选到对所有区间起点都适用的窗口。`ridout_word_window` 从明确写出的分母逼近下界推出一般代数数的渐近位置界；代数性蕴含该逼近下界的步骤引用 Ridout 原定理。[二次方程](DecimalBlocks/QuadraticWindows.lean) · [分母逼近与窗口](DecimalBlocks/RidoutWindows.lean)
- `SparseCopies.exact_window` 和 `folded_exact` 对稀疏 1 的实际小数验证每个尺度恰好 $9^r$ 的最大值。`sqrt_two_sparse_34_exact` 从前 34 倍都例外且数字 2 间距趋于无穷，推出指定区间的例外数恰为 $10\cdot9^{r-1}$（$r\ge1$）。`rational_spacing` 验证另一随机构造所用的有理数间距。随机估计、连分数部分商界与正熵推论的验证范围分别见[反例](../sparse-copies.md)和[正熵证明](../entropy-exceptions.md)。[Lean 文件](DecimalBlocks/SparseCopies.lean)

## 假想尾部的间距与孤立块

| 数学结果 | Lean 检验范围 |
|---|---|
| 相邻间距的重复 | 对 $\sqrt2$ 的实际 0、2 尾部，检验超出每种间距十一次配额的总数及至少十二次的结论。[GapMultiplicity](DecimalBlocks/GapMultiplicity.lean) |
| 两个 2 之间的短距离 | 从平方进位推出多尺度的数对下界，进而在前 $H^2$ 位中找到同一距离的至少 $1+\log_4 H$ 对，适用于充分大的 $H=4^s$。[RepeatedDistances](DecimalBlocks/RepeatedDistances.lean) |
| 按区间、余类累积进位 | 检验有序位置对在任一有限区间和指定余类中的必要计数，以及从傅里叶不等式求下极限常数的代数步骤。中间的测度极限与傅里叶论证见[纸面证明](../residue-carry.md)。[ResidueCarry](DecimalBlocks/ResidueCarry.lean) |
| 等间距段与稀疏加法基 | 以 Ridout 分母估计为输入，对真实数位验证段长一致为 $o(s)$ 及段起点的对数增长率。另检验三段等差数列中的多重无序表示；无限构造和概率论证见[笔记](../gap-plateaux.md)。[GapPlateaux](DecimalBlocks/GapPlateaux.lean) · [SpacedBasis](DecimalBlocks/SpacedBasis.lean) |
| 孤立整数块与例外数 | 检验 202 的反复出现、仅有 202 时例外的整数判别及 $9^{r-4}$ 下界。对每个固定正整数块的复制模型，另从起点 1 直接证明 $9^{r-L}$ 下界。[GeneralCleanSuffix](DecimalBlocks/GeneralCleanSuffix.lean)对任意 $b,bc$，正整数倍率 $c$ 不是 10 的幂且两块都能被任意长的零隔开时，检验一致 $o(9^r)$ 及显式有限上界。202 的精确极限、更一般的单块常数和更强的逐位上界见[纸面计算](../cluster202.md)。[Cluster202](DecimalBlocks/Cluster202.lean) · [IsolatedClusters](DecimalBlocks/IsolatedClusters.lean) |

## 从源码复核

在本目录运行。已有本项目的 Lake 依赖时，首条命令即可重检全部正式定理。

~~~sh
lake build
lake env lean --run CheckThresholds.lean ../two-digit-thresholds.csv
lake env lean --run CheckThresholds.lean ../two-digit-thresholds.csv 07
~~~

首次安装时使用 [elan](https://github.com/leanprover/elan)，进入本目录后它按照 `lean-toolchain` 选择版本。先运行 `lake update` 下载 mathlib 和依赖。若环境中旧版 macOS 链接器导致 mathlib 的原生缓存工具报告 `SG_READ_ONLY`，可改用解释器获取缓存，再构建项目。

~~~sh
MATHLIB_NO_CACHE_ON_UPDATE=1 lake update
lake env lean --run .lake/packages/mathlib/Cache/Main.lean get Mathlib.Data.Real.Irrational Mathlib.Tactic
lake build
~~~

需要原生复算两位词表时，下面是本机成功使用的 macOS 链接命令。

~~~sh
lake env lean -c /tmp/CheckThresholds.c CheckThresholds.lean
lake env leanc -O3 -Wl,-no_data_const -o /tmp/check-thresholds /tmp/CheckThresholds.c
/tmp/check-thresholds ../two-digit-thresholds.csv
~~~

[单数字证书生成器](generate_digit_certificates.py)可以重新生成 4、6、8、9 的四份 Lean 源文件。通常构建直接使用已附带的证书。生成器的输出必须满足 Lean 证明中定义的覆盖与转移条件。

可直接从库中查看一个定理的依赖。下面的输入查询研究主结果、单数字精确值和关于 $\sqrt2$ 自身的结果。

~~~sh
lake env lean --stdin <<'LEAN'
import DecimalBlocks
#print axioms DecimalBlocks.wordThreshold_root_limit
#print axioms DecimalBlocks.single_digit_table_isLeast
#print axioms DecimalBlocks.sqrt_two_recurrentWords
LEAN
~~~

上述三项的输出均只有 Lean/mathlib 的标准基础公理 `propext`、`Classical.choice` 和 `Quot.sound`。项目自身的证明源码没有 `sorry`、自设公理或 `native_decide`。


## 多项式词复杂度与数位和

[WeakSumsetEndpoints](DecimalBlocks/WeakSumsetEndpoints.lean) 检查终止参照的两侧取整及正进位的变差；[WeakTenfoldSpread](DecimalBlocks/WeakTenfoldSpread.lean) 检查从平方和到尺度分布的有限估计；[WeakCommonSumCentres](DecimalBlocks/WeakCommonSumCentres.lean) 检查两种数字在共享中心的严格配对和短缺颜色的传播，[WeakCommonSumScale](DecimalBlocks/WeakCommonSumScale.lean) 检查周期段端点递推和截断配对不等式。[AlgebraicDigitSums](DecimalBlocks/AlgebraicDigitSums.lean) 将有序幂展开分成互异与重复下标，验证加权测度下从高阶矩降至一阶矩的 Hölder 不等式、低阶项的吸收及向任意多个固定中间位置添加不同的外端配对。[WeakBinaryLongwords](DecimalBlocks/WeakBinaryLongwords.lean) 检查四位词库分类。Liouville 逼近、对角乘积的范数估计、Parseval 的应用及渐近衔接采用各页书面证明。

[LocalDictionaryWindows](DecimalBlocks/LocalDictionaryWindows.lean) 从库内长窗抽取短周期并检验固定权算式。[WeakBinaryBlocks](DecimalBlocks/WeakBinaryBlocks.lean) 验证二元三位词分类、滞后进位和 37 倍观察。[WeakBinarySumset](DecimalBlocks/WeakBinarySumset.lean) 验证平方消元、模 729 周期数字和大表示数的进位检测。[WeakPairCovers](DecimalBlocks/WeakPairCovers.lean) 检验九组平移的全实数块覆盖及四列进位证书，[WeakPairRecurrence](DecimalBlocks/WeakPairRecurrence.lean) 检验另外两种目标的反复命中证书。[WeakPairSumCycles](DecimalBlocks/WeakPairSumCycles.lean) 核验将位置和结论推广到 21 对数字所用的循环。[WeakTenfoldFourier](DecimalBlocks/WeakTenfoldFourier.lean) 检查等差段的异位配对和有限集合的边界计数；十重位置和的 Parseval 论证见[完整证明](../weak-tenfold-energy.md)。子空间区间定理、Kaneko 定理、级数摊销以及据此给出的渐近不等式，在对应笔记中逐步衔接。

[WeakDigitArithmetic](DecimalBlocks/WeakDigitArithmetic.lean) 检验有限词库之外的窗口如何控制大进制的相邻变化。[WeakDigitDynamics](DecimalBlocks/WeakDigitDynamics.lean) 检验真实数位的仿射转移及指定有向词的计数。[WeakDigitTranslates](DecimalBlocks/WeakDigitTranslates.lean) 从实际小数证明五个平移每五位必有 7 或 8。[BinaryPowerWindows](DecimalBlocks/BinaryPowerWindows.lean) 从显式的单步二元词分解假设抽出两个相同子块。数位变化的文献下界、Hausdorff 维数和无穷尺度推论见各自的书面证明。

[InterleavedRotations](DecimalBlocks/InterleavedRotations.lean) 验证完整交错的单射、旋转增量序列的有限加权求和恒等式、十进位权非消去，以及代数独立数值的非恒定有理仿射组合超越。[LocalPrefixComplexity](DecimalBlocks/LocalPrefixComplexity.lean) 将实际词的相等变成稀疏分母的逼近，再由分离推出有限前缀内的词数。[WordLibrarySums](DecimalBlocks/WordLibrarySums.lean) 从实际十进窗口和同余抽取逼近整数的误差，且直接从平方根范数证明取前 $m$ 个窗口、$36m10^m<10^n$ 时的全权重单射。[QuadraticRepeatUnits](DecimalBlocks/QuadraticRepeatUnits.lean) 验证二次共轭方程与模根配对，[SmoothBaseDigits](DecimalBlocks/SmoothBaseDigits.lean) 检验小系数展开及大进制数字的取整控制。Masser、子空间定理、Plünnecke 与卷积熵定理是各对应笔记引用的外部结果。

[UniformDigitCoupling](DecimalBlocks/UniformDigitCoupling.lean) 与 [CappedDigitMixture](DecimalBlocks/CappedDigitMixture.lean) 检查有限数字耦合证书与边缘的凸分解，[FiniteCouplingReverseHolder](DecimalBlocks/FiniteCouplingReverseHolder.lean) 证明有限概率不等式。[ExceptionalSumFibres](DecimalBlocks/ExceptionalSumFibres.lean) 检查带真实进位的反对角计数。[ReflectedWordRenewal](DecimalBlocks/ReflectedWordRenewal.lean) 验证反射双词生成函数的消元、极限方程化简及单调下界；复解析和渐近估计为纸面证明。[ShiftedNormCappedMass](DecimalBlocks/ShiftedNormCappedMass.lean) 处理范数的行列式整除与分隔，[PrimeWindowPacketCoverage](DecimalBlocks/PrimeWindowPacketCoverage.lean) 处理松弛分母的单位指数同余。各结论的作用范围见[研究方向](../research-directions.md)。

[DecimalTranslationHamming](DecimalBlocks/DecimalTranslationHamming.lean) 验证任意进制的单列进位、整段求和时中间进位相消，以及相邻两个相反端点至少有一列失配。每个十进列都能改用 \(\{0,1,4,6,8,9\}\) 中的一对数字，同时保留进位和相等状态。绝对值至多 5 的差各有至少两个不同起始字，绝对值至多 8 的差可令两字均小于 9。路径匹配公式及整数网格的末位修正见[书面证明](../decimal-translation-hamming.md)。

[EightBlockPairCover](DecimalBlocks/EightBlockPairCover.lean) 与 [EightBlockSynchronization](DecimalBlocks/EightBlockSynchronization.lean) 验证有序进位、选窗及相邻块接缝。所有有序状态的有限搜索在 C++ 运行。[NineRowForbiddenDigits](DecimalBlocks/NineRowForbiddenDigits.lean) 计算十字的局部排除表。[CriticalLagCarry](DecimalBlocks/CriticalLagCarry.lean) 验证八行精确重置、九行终止、集合接缝及同一对十列目标对十个字分别奏效。[OddLagJointReturn](DecimalBlocks/OddLagJointReturn.lean) 核验导出共同分母的整数行列式与赋值计算所用的交错多项式。概率极限、素数选择和全圆上下界的完整推导见对应手稿。

[ForbiddenWordWindows](DecimalBlocks/ForbiddenWordWindows.lean) 验证任意长度子词的两值进位、两种符号的模单射以及循环窗口参数。[TwoScaleBlockWordForcing](DecimalBlocks/TwoScaleBlockWordForcing.lean) 核验两层构造的指标、缩放和全十字的有限阻断。局部引理涉及的全部诱导子图正性与连续区间覆盖的书面证明分别在 [带权循环窗口](../cyclic-forbidden-window-bound.md) 和 [两层全词库覆盖](../two-scale-block-word-forcing.md)。
