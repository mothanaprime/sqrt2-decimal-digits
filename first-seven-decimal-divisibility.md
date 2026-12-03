# 最先命中全 7 词的乘数能削去多少个末零？

令 $F(h)$ 为使 $k\sqrt2$ 小数点后前 $h$ 位全是 7 的最小正整数 $k$。
若 $F(h)=10^t u$，便可把这个首词转为 $u\sqrt2$ 从第 $t+1$ 位起的真词。
写 $t(h)=\max\{t:10^t\mid F(h)\}$。每个 $h\ge1$ 的 $F(h)$ 都不等于任何纯十幂，而且

$$
     10^{t(h)}\ll h,\qquad
     10^{t(h)}\gg h\quad\text{对无穷多个 }h .
$$

因此从最小乘数削去全部末零后，所得 $u$ 总有 $u\gg 10^h/h$，在无穷多个词长又有 $u\ll 10^h/h$。这给出这项转移能达到的精确量级。它仍允许同一个全 7 词在比 $F(h)$ 大得多的纯十幂处出现。

## 只用模 16 选出一个 Pell 族

设 $\lambda=1+\sqrt2$，$P_j+Q_j\sqrt2=\lambda^j$，$A=(16+9\sqrt2)/7$。对 $h\ge1$ 有

$$
\begin{split}
 16\mid F(h)\quad\Longleftrightarrow\quad&
 \text{存在正偶数 }m\text{ 使 }1<\lambda^{24m}/10^h<A,\\
 &\text{此时 }F(h)=7Q_{24m}/9.
\end{split} \tag{1}
$$

用既有的 41 个区间按 $n=\lceil\log_\lambda 10^h\rceil\bmod24$ 选最小乘数。该表的次序在所有 $h\ge1$ 已经正确。事实上任何合格项满足 $-7/10^h<Q\sqrt2-P<2/10^h$，所以两个不同 $Q$ 的 $P+Q\sqrt2$ 严格按 $Q$ 排列，其差至少 $2\sqrt2-9/10^h>0$。同 $Q$ 则 $P$ 唯一。每个模 24 余类在相位下端都有表内可行点，表的有限搜索盒由上界 $a+b/\lambda\le29$ 和 $|a-\lambda b|<7\lambda$ 保证。[41 个区间的推导](first-seven-multiplier.md) · [二次域精确枚举](sqrt2_seven_scale_extrema.py)

取 $0\le r<24$ 的区间初始状态 $P+9K\sqrt2$，沿该区间的所有候选状态由乘 $U^j=\lambda^{24j}$ 得到。写 $U=u+v\sqrt2=768398401+543339720\sqrt2$。一次更新为

$$ P'=uP+18vK,\qquad K'=(v/9)P+uK.$$

于是 $P'\equiv P\pmod {16}$，$K'\equiv K+8P\pmod {16}$。只需查看初始 $8\mid K$ 的区间，一共八个。对表中每行按原有有限算式直接检查，结果如下。

| $r$ | 初始元素 $P+9K\sqrt2$ | 带来的结果 |
|---|---|---|
| 0 | 7 | 整个相位 $1<s<\lambda$，$s=\lambda^n/10^h$ |
| 9 至 14，各一区间 | $39202+27720\sqrt2$ | $P$ 偶且 $K=3080\equiv8\pmod {16}$，所有后继仍余 8 |
| 23 | $7\lambda^{24}$ | 相位 $1<s<(2+7\sqrt2)/7$ |

剩下两行是同一族。以 $y=\lambda^{24m}/10^h$ 为统一变量，第一行覆盖 $(1,\lambda)$，末行覆盖 $(\lambda,A)$。$y=1,\lambda$ 会使两个非平凡整数幂相等，取域范数即可排除。$y=A$ 时范数将给 $10^{-2h}=94/49$，同样不可能。该族内 $K=7Q_{24m}/9\equiv 8m\pmod {16}$，得到 (1)。特别地，$16\mid F(h)$ 就有 $7\mid F(h)$，从而排除 $10^t$ 的所有 $t\ge4$。$F(1),F(2),F(3),F(4)=9,125,702,3080$ 加上 $F$ 单调，排除了余下四个纯十幂。

## 末零数的极限频率

当 $m>0$ 时，对 $p=2,5$ 均有 $v_p(Q_{24m})=v_p(v)+v_p(m)$，其中 $v_2(v)=3,v_5(v)=1$。在 $(u+v\sqrt2)^m$ 的根号系数中，奇次 $j=1$ 项有上述赋值。其他奇次 $j\ge3$ 由 $j\binom mj=m\binom{m-1}{j-1}$ 和 $(j-1)v_p(v)>v_p(j)$ 得严格更高的赋值。这里可直接从二项式证明，Lucas 数列赋值的一般公式可见 Sanna。[Sanna, *The p-adic valuation of Lucas sequences*, 2016](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf)

固定 $r\ge4$，令 $M_r=2^{r-3}5^{r-1}=10^r/40$、$a=24\log_{10}\lambda$、$w=\log_{10} A$。由 (1) 精确得到

$$ 10^r\mid F(h)\quad\Longleftrightarrow\quad
       \exists m\in M_r\mathbb Z_{>0}:\quad am-w<h<am. \tag{2} $$

每个区间长 $w\approx0.613206<1$，各区间互不相交。因 $aM_r$ 无理，${aM_r j}$ 等分布，故 (2) 在正整数词长中的自然密度为

$$ \frac{w}{aM_r}
   =\frac{40\log A}{24\log\lambda}\,10^{-r}
   \approx2.66999794\,10^{-r}. $$

条件于 $10^r\mid F(h)$，$\log y$ 在 $[0,\log A]$ 上等分布。由 $Q_{24m}=(\lambda^{24m}-\lambda^{-24m})/(2\sqrt2)$，$F(h)/10^h$ 的条件极限分布是区间 $[7/(18\sqrt2),7A/(18\sqrt2)]$ 上的对数均匀分布；条件于末零数恰为 $r$ 也有同一分布，由两个相邻尾事件相减即可。

## 单个词长可达到的最大末零数

若 $t=t(h)\ge4$，(2) 给 $h>a10^t/40-w$，故 $10^t<40(h+w)/a$。当 $t\le3$ 时全局上界只需改常数。

反向令 $x_r=\{aM_r\}$。这些数按 $x\mapsto\{10x\}$ 迭代，无理性保证无穷多个 $r$ 有 $0<x_r<0.9$，否则 $aM_4$ 的十进制会从某位起全是 9。因 $0.6<w<1$，对每个这样的 $r$ 都有 $1\le j\le4$ 使 $0<\{jx_r\}<w$。当 $x_r<w$ 取 $j=1$。当 $x_r\ge w$，令 $y=1-x_r>0.1$，取首个 $j$ 使 $jy>1-w$；则 $j\le4$，且 $jy\le2(1-w)<1$。令 $m=jM_r,h=\lfloor am\rfloor$，(2) 给 $10^{t(h)}\ge10^r\ge10h/a$，且这些 $h$ 趋于无穷。由首击本身的 $F(h)\asymp10^h$ 即得开头的剩余乘数结论。

整数复算逐项核了 41 段和 19 个不同的初始整数状态。$h=4593$ 与 $22966$ 的首击分别有恰好 4 与 5 个末零，脚本另以整数平方根确认这两个首击的全部指定数位。Lean 证明 24 步的整数更新、19 个状态的模条件、任意次迭代后的 $16\mid K\Rightarrow 7\mid K$。区间选择、赋值和等分布采用上述书面证明。[复算脚本](first_seven_decimal_divisibility.py) · [Lean 文件](Formal/DecimalBlocks/FirstSevenDivisibility.lean)

## 全部接近最小尺度的乘数

固定有理目标 $a/q\in[0,1]$。若某个整数 $k\ge1$ 满足 $\|k\sqrt2-a/q\|\le10^{-h}$，则它的 2、5 光滑部分满足

$$
 \log\!\left(2^{v_2(k)}5^{v_5(k)}\right)
 \ll_q \log(2+k/10^h)\,\log\log(3+k).                         \tag{3}
$$

因而对任一固定 $C$，全部 $k\le C10^h$ 的合格乘数同时满足 $v_2(k)+v_5(k)=O_{C,q}(\log(2+h))$。它们都必须含有大小至少 $10^h/(2+h)^{O_{C,q}(1)}$ 的与 10 互素的因子。这里 $k\gg_q10^h$ 来自非零整数范数的绝对值至少为 1。每个固定周期词的无限重复给出一个固定有理目标；它的每个 $h$ 位前缀柱中的点均满足上述圆距上界。对每个固定名次也适用，因为每段 $O(10^h)$ 个连续乘数的旋转点能以小于半个柱宽的网距覆盖圆周。这个结论允许 $C$ 大到覆盖表外的任意指定有限名次。

令 $Q=qk$，选整数 $P$ 使 $0<|Q\sqrt2-P|\le q10^{-h}$。写 $z=P+Q\sqrt2>0$、$D=z\bar z$，有 $1\le |D|\ll_q 1+k/10^h$。取 $\epsilon=\lambda^2$，写 $z=\beta\epsilon^j$，其中 $1\le\beta<\epsilon$、$j\ll_q\log(3+k)$。因 $\epsilon$ 是代数整数单位，$\beta,\bar\beta$ 均为代数整数，$\bar\beta=D/\beta$。故绝对对数高度满足 $h_{\rm Weil}(\beta/\bar\beta)\ll \log(2+|D|)$。差分有精确分解

$$
  2Q\sqrt2=\bar\beta\,\epsilon^{-j}
       \big((\beta/\bar\beta)\epsilon^{2j}-1\big).
$$

在 $\mathbb Q(\sqrt2)$ 中 2 分歧、5 惰性，各只有一个上方素理想。共轭保持其赋值，故 $\beta/\bar\beta$ 是局部单位。$\bar\beta$ 的素理想赋值由 $\log |D|$ 控制。括号内非零，因为 $Q>0$。对其中两个局部单位应用 Yu 定理 1，第二个底数 $\epsilon$ 固定，指数为 $1,2j$，便有素理想赋值 $O(\log(2+|D|)\log(2+|j|))$。为直接满足原文 (1.2)，$p=2$ 时把域扩大到含 $\zeta_3$，$p=5$ 时扩大到含 $i$，扩域次数和赋值规范化因子都是固定常数。分别取 $p=2,5$ 即得 (3)。此处使用发表的 $p$ 进对数定理；上述 Lean 模块只处理精确首击的整数递推。[Yu, *p-adic logarithmic forms and group varieties II*, Theorem 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf)
