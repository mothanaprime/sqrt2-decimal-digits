# 怎样从一组乘数的覆盖证明单个数的词熵为正？

令 $p_x(k)$ 为 $x$ 的小数部分中出现过的不同 $k$ 位串数，按固定长度保留前导零，令 $h(x)=\lim_{k\to\infty}\log p_x(k)/k$。本页给出一个足以对 $\beta=\sqrt2-7/9$ 证明正熵的定量目标，并记录对它本身的精确有限尺度计算。

## 乘数的个数和大小各花多少？

给定非空有限正整数集合 $M$，记 $U_x(k,M)$ 为所有 $mx$（$m\in M$）的小数展开合计出现过的不同 $k$ 位词数。对每个整数 $s\ge0$，只要 $\max M\le10^s$，就有
$$
U_x(k,M)\le2|M|\,p_x(k+s).\tag{1}
$$
固定 $m\in M$。已知 $x$ 在某位置起的 $k+s$ 位词 $a$，该处尾数属于 $[a10^{-k-s},(a+1)10^{-k-s})$。乘以 $m$ 后的区间长至多 $10^{-k}$，取小数部分后至多跨两个 $k$ 位柱。两种候选词的整数标签是 $\lfloor ma/10^s\rfloor+e\pmod{10^k}$，$e\in\{0,1\}$。对所有输入词及所有乘数取并集即得 (1)。这一比较允许不同的词处在完全不同的迭代时刻。[真实数字的 Lean 计数](Formal/DecimalBlocks/MultiplierEntropy.lean)

沿某列 $k\to\infty$，若 $\log|M_k|=o(k)$、$\max M_k\le 10^{s_k}$、$s_k/k\to\sigma<\infty$，且 $U_x(k,M_k)\ge\exp(uk)$，其中 $u>0$，则
$$
h(x)\ge u/(1+\sigma).
$$
这是把 (1) 取对数、除以 $k$，再用 $\log p_x(k+s_k)/(k+s_k)\to h(x)$ 得到的。下界也适用于覆盖数的对数增长率下极限为 $u$，只需先对任意 $u'<u$ 使用上述形式。Lean 定理 `entropy_from_coverage` 从实际混合词数的指数下界一直得到单轨道熵的不等式。[极限推导](Formal/DecimalBlocks/MultiplierEntropy.lean)

## 把 Furstenberg 的联合稠密性写成具体目标

取二的幂 $M=\{2^j:0\le j\le J\}$。令 $J_x(k)$ 是这些轨道合起来包含所有 $10^k$ 种词所需的最小 $J$。对无理数 $x$，Furstenberg 的定理应用于乘法独立的 2 和 10，使 $J_x(k)$ 对每个 $k$ 有限。取 $k$ 位柱的内部开区间即可消除端点歧义。[Furstenberg 原文，定理 IV.1](https://mathweb.ucsd.edu/~asalehig/F_Disjointness.pdf#page=48)

若沿无穷多个 $k$ 有 $J_x(k)\le Ck$，取 $J=\lfloor Ck\rfloor$、$s=\lceil J\log_{10}2\rceil$，上面的定理给
$$
h(x)\ge \frac{\log10}{1+C\log_{10}2}.\tag{2}
$$
因此每个有限的 $C$ 都足以给出正熵。更弱地，只要这些轨道合计覆盖 $\exp(uk)$ 个词，任意固定 $u>0$，也能推出正熵。反过来，若 $h(x)=0$，则对每个固定 $C$，即使允许 $j\le Ck$ 这些乘数，合计出现的词也只有 $\exp(o(k))$ 个。在全覆盖版本中，(2) 超过 $\log(5+\sqrt{21})$ 所需的斜率是
$$
C < \frac{\log10/\log(5+\sqrt{21})-1}{\log_{10}2}=0.0626752089\ldots.
$$
只求数字 7 无穷多次，$h(\beta)>\log9$ 已够，相应充分斜率放宽到 $0.1592918906\ldots$。[平移不变性及单数字阈值](word-entropy-affine.md)

Bourgain–Lindenstrauss–Michel–Venkatesh 定理 1.8 对满足固定丢番图下界的无理数，证明 $\{2^j10^n x:0\le j,n\le L\}$ 模 1 在尺度 $(\log\log L)^{-\kappa}$ 上稠密。二次无理数满足该假设。直接用此式保证命中所有 $k$ 位柱，要令 $(\log\log L)^{-\kappa}<10^{-k}/2$。它给出的 $j$ 上限远大于 $k$。式 (2) 所问的只是控制 $j$；十进制移位的次数 $n$ 可任意大。对 $\sqrt2$ 与上述平移，线性上限和线性层数中的指数覆盖仍待证明。[原论文定理 1.8](https://math.huji.ac.il/~elon/Publications/Effective_Furst.pdf#page=3)

## 二百万位究竟能证实什么？

用整系数不等式认证 $\beta$ 的前 $N=2{,}000{,}000$ 位。设 $D=10^N$，先算候选整数 $A$，再用精确整数值核对 $(9A+7D)^2\le162D^2<(9A+7D+9)^2$。因 $A\ge0$，该不等式即证 $A=\lfloor D\beta\rfloor$。随后逐位滑窗，允许重叠。运行 `python3 entropy_prefix.py` 即可复算，无第三方依赖。平方不等式到前缀取整的通用引理已通过 Lean；二百万位的具体数值和滑窗统计由 Python 精确计算。[复算程序](entropy_prefix.py) · [平方证书的 Lean 引理](Formal/DecimalBlocks/QuadraticEntropy.lean)

| 词长 $k$ | 前二百万位中不同词数 | 最后一种新词的结束位置 |
|---:|---:|---:|
| 1 | 10 | 19 |
| 2 | 100 | 702 |
| 3 | 1,000 | 5,978 |
| 4 | 10,000 | 90,336 |
| 5 | 100,000 | 1,030,581 |
| 6 | 864,343 | 1,999,989 |

特别地，$p_\beta(5)=10^5$，而 $p_\beta(6)\ge864343$。长度 6 的下界给 $\log p_\beta(6)/6\ge2.27828749\ldots$，高于 $\log(5+\sqrt{21})=2.25994642\ldots$。但 $h(\beta)=\inf_{k\ge1}\log p_\beta(k)/k$。任意有限前缀都可以接成最终周期的小数，所以即使某个尺度已经覆盖所有词，这次计数本身仍未给出渐近熵的任何正下界。
