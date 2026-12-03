# 代数无理数的前缀词数与多项式上界

令 $p_x(m)$ 为某个整数进制下，在 $x$ 的全部小数位中出现的长度 $m$ 的词数。下文的局部计数 $P_x(m;N)$ 只取前 $N$ 个起点，允许窗的末端延伸到第 $N+m-1$ 位。本文推论适用于 $\sqrt2$、$\sqrt2-7/9$ 及一般实代数无理数。

## 文献给出的量词

| 来源 | 对块长的量词及结论 |
|---|---|
| Adamczewski–Bugeaud–Luca，2004，定理 2；Adamczewski–Bugeaud，2007，定理 1 | 每个 $C>0$，所有充分大的 $m$ 都有 $p_x(m)>Cm$。前一篇的定理 1 给出前缀重复导致超越的判据。Bilu 的 Bourbaki 讲稿定理 3.1 回顾了这个结果。[2004 原文](https://numdam.org/item/10.1016/j.crma.2004.04.012.pdf) · [2007 原文](https://annals.math.princeton.edu/2007/165-2/p04) · [Bilu 讲稿](https://numdam.org/item/AST_2008__317__1_0.pdf) |
| Bugeaud，2008，定理 1、2 | 给定代数次数与高度，可显式计算 $M$，使每个 $m\ge1$ 有 $p_x(m)\ge (1+1/M)m$。若前 $L$ 位可与某个对所有块长满足 $p_w(m)\le Cm$ 的无限词匹配，另有 $L,C$ 与高度、次数之间的显式限制。[作者稿](https://irma.math.unistra.fr/~bugeaud/travaux/ComplEff1.pdf#page=2) |
| Bugeaud–Evertse，2008，定理 2.1 | 每个 $\eta<1/11$ 及 $C>0$，存在无穷多个 $m$ 使 $p_x(m)>Cm(\log m)^\eta$。[原文](https://arxiv.org/pdf/0709.1560#page=3) |
| Stephan，2026 年 10 月、11 月预印本 | 同一上极限命题分别达到每个 $\eta<1/4$ 和每个 $\eta<1/2$。11 月稿使用可变局部权的统一区间定理。11 月稿的注 8.1 也明确指出逐类使用固定权区间可得每个 $\eta<1/3$。论文附录给出外部 Lean 库及定理名。[10 月稿](https://arxiv.org/abs/2610.30937) · [11 月稿定理 A](https://arxiv.org/html/2611.16536v1#S1) |

这些一般结果仍与 $p_x(m)=O(m^{1+\delta})$ 相容，任意固定 $\delta>0$。只知道词熵为零容许更快的次指数增长。一般词复杂度的 $1/3$ 归属于 [Stephan 的注 8.1](https://arxiv.org/html/2611.16536v1#S8)。以下是从区间形式的子空间定理推出的局部结论，并说明哪些尺度可同时使用。

## 同一批尺度上全部小高度有理仿射变换

固定实代数无理数 $\alpha$、常数 $B>0$，令 $K\le k<2K$、$N=10^k$，$1/K\le y\le1/2$。在下列数量的例外 $k$ 之外，令

$$m=\left\lceil (yN+B\log N)/\log 10\right\rceil.$$

则每个 $\beta=(a\alpha+b)/c$ 同时满足 $P_\beta(m;N)=N$，其中 $a,b,c\in\mathbb Z$，$1\le |a|,c\le N^B$，$b$ 任意。也就是在每个这样的数上，前 $N$ 个起点全部读出不同的词。导出它的两种上界为

$$
\#\{\text{例外 }k\}\ll_{\alpha,B}
\begin{cases}
 y^{-3}(\log(2/y))^2 & \text{用已发表的 Evertse–Ferretti 定理 2.3},\\
 y^{-2}(\log(2/y))^2 & \text{用 Stephan 预印本定理 2.1}.
\end{cases} \tag{1}
$$

证明只需控制 $1\le |a|\le N^B,\ 0\le i<j<N$ 的两项频率 $W=a(10^j-10^i)$。同词给某个 $h\in\mathbb Z$ 使 $|(10^j-10^i)\beta-h|<10^{-m}$，乘上 $c$ 即得 $\|W\alpha\|<c10^{-m}\le e^{-yN}$。平移的 $b(10^j-10^i)$ 是整数。下文估计存在后一见证的尺度数。

1. 设 $d=[\mathbb Q(\alpha):\mathbb Q]$。Liouville 不等式给 $\|W\alpha\|\gg_\alpha |W|^{1-d}$，而 $|W|\le N^B10^j$，故每条见证有 $j\ge c_\alpha yN$，对所述参数范围内充分大的 $K$ 一致。取 $T=\exp(Dj)$，其中 $D$ 为固定大常数，将误差放宽到 $e^{-yj}$。
2. 按[两项稀疏分母的子空间论证](prime-multiplier-word-laws.md)，取 $z_1=a10^i,z_2=a10^j$ 和最邻近的整数 $p$，以小线性式 $L=\alpha(z_2-z_1)-p$。在固定有理子空间 $V$ 的坐标中，先以 $z_1,z_2$ 的独立限制为基，不足时加入 $p$。在无穷位将 $p$ 或一个系数非零的坐标换为 $L$，在有限位保留坐标。若 $L$ 在 $V$ 恒零，便不含见证。在正规闭包的每个无穷位可选共轭形式以读取同一个小误差。对保留的稀疏坐标，其无穷位对数上界分别为 $i\log10,j\log10$ 加 $O_B(\log N)$；在 $2,5$ 上的相应上界为 $-i\log p_v,-j\log p_v$，其中 $p_v$ 为下方素数，各处按局部次数归一化。小形式上界为 $-yj+O_V(1)$。名义上界跨所有位、坐标之和至多 $-yj$，因为被替换的稀疏坐标在有限位仍保留负贡献。归一化行列式的固定常数及 $O_B(\log N)$ 项可吸入 $yj$，由于 $j\gg yN$ 且 $y\ge1/K$。
3. 每个地方分别将名义上界减去行内平均，再除以 $Dj$。在给定 $K,y,V$ 时，所有这样得到的权仅依赖一个参数 $i/j\in[0,1]$。取 $D$ 足够大，使各处坐标权有同一组非负上界 $\gamma_v$，支撑于无穷处和 $2,5$ 以上，且 $\sum\gamma_v\le1$。固定权版只须在 $i/j$ 上按小固定倍数的 $y$ 分格，共 $O(1/y)$ 组权。舍入引入 $O(yj)$，选择网格常数使它小于负裕量的一半。将固定形式数上界 $R$ 放大到使固定支撑 $S_1$ 满足 $\#S_1\le R^{\dim V}$。多权版对整族一次取区间，无须网格。两版都给扭曲高度 $\ll T^{-c_V y}$，常数可用略小的 $c_V$ 吸收。[已发表的定理 2.3 及命题 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf) · [预印本定理 2.1](https://arxiv.org/html/2611.16536v1#S2)
4. 一次应用产生 $O(y^{-2}\log(2/y))$ 个高度区间 $[T_0,T_0^{O(1/y)})$。因 $c_\alpha y10^k\le j\le10^k$，一个区间至多涉及 $O(\log(2/y))$ 个 $k$。初始高度门槛的对数为 $O(1+1/y)$，这里已越过。所有权可能给出的例外真子空间来自只依赖固定形式的一份有限表。取各空间中有理点的张成空间，重复第 2、3 步，总维数严格下降，全部节点的表仍然固定有限。在一维空间中，$L$ 在整数点上只能取一个固定数的整倍数，零值也不是见证。将有限节点上的界加总即得 (1)。这一递降也处理给定 $i$ 的极大公因子和趋近固定周期的情形。[项目中对固定表递降的说明](prime-multiplier-word-laws.md)

## 端点的对数修正及其适用范围

设 $s=3$ 或 $2$，分别对应 (1) 的两行。取 $y=A(\log K)^{2/s}K^{-1/s}$，$A$ 为足够大的固定常数。每个充分大的二进区间 $[K,2K)$ 至少有半数 $k$ 满足上述同时结论。因 $m\asymp yN$、$\log m\asymp K$，对固定的 $\alpha$，沿这些块长

$$p_\alpha(m)\ge P_\alpha(m;N)=N\gg_{\alpha,B}m\,\frac{(\log m)^{1/s}}{(\log\log m)^{2/s}}. \tag{2}$$

事实上同个 $N$、同个下界对全部上述 $\beta$ 都成立。若将固定 $A$ 换成足够缓慢趋于无穷的 $A_K$，保持 $y=o(1)$，(1) 给坏 $k$ 的比例 $O(A_K^{-s})$。于是同样的前缀单射在自然密度一的**尺度指数 $k$** 上成立，(2) 的右侧相应除以 $A_K$。任意固定 $\delta>0$ 时，$N<m^{1+\delta}$ 在大尺度成立，故只看前 $m^{1+\delta}$ 个起点就已看到 (2) 的全部词。

局部可排除的范围可直接从 (2) 读取。例如使用多权输入，若对所有大块长，前 $m^{1.001}$ 个起点的不同词数是 $o(m\sqrt{\log m}/\log\log m)$，则该小数不能代表代数无理数。若上界放宽为 $O(m^{1.001})$，它容得下 (2)。把 $m$ 取成 $N^{1-\varepsilon}$ 相当于 $y\asymp N^{-\varepsilon}$，而尺度数只有 $\asymp\log N$，(1) 的右侧会超过全部尺度数。因此这个计数还无法给出任何固定幂的超线性下界。

[Lean 模块](Formal/DecimalBlocks/LocalPrefixComplexity.lean)核验了实际小数中一次同词如何给出有理仿射变换之前的稀疏分母逼近，以及排除这些逼近时前缀词数恰为 $N$。区间定理、子空间递降及密度估计在正文论证。11 月预印本的外部 Lean 库此次未在本项目重编。

## 恰有二次词复杂度而所有位置都难以碰撞的模型

存在只用 $0,1,2,3$ 的十进制小数，使每个长度 $m$ 恰有 $(m+1)^2$ 个不同词。存在常数 $c,C>0$ 使每段连续 $\lfloor cm^2\rfloor$ 个起点均无重复，且每段连续 $\lceil Cm^2\rceil$ 个起点都已读齐全部词。相同的结论对下述给定旋转角的每个截距组合成立。另外，用指定的二次无理转角可将两个范围分别取为 $m^{2-\varepsilon}$ 和 $m^{2+\varepsilon}$，对每个固定 $\varepsilon>0$ 与充分大的 $m$ 有效。

取 $0<\theta_1,\theta_2<1$，使 $1,\theta_1,\theta_2$ 在 $\mathbb Q$ 上线性无关。任取截距 $z_1,z_2\in[0,1)$，写

$$e_h(n)=\lfloor z_h+(n+1)\theta_h\rfloor-\lfloor z_h+n\theta_h\rfloor,\qquad d_{n+1}=2e_1(n)+e_2(n).$$

一个数字可还原两个二进位。对于起始相位 $t\in[0,1)$，某一维的长度 $m$ 词的前 $j$ 位和是 $\lfloor t+j\theta\rfloor$。因而词对应于分点 $\{-j\theta\}$（$0\le j\le m$）确定的 $m+1$ 个半开区间。跨过任何内部分点时至少一个前缀和增加，因此不同区间产生不同词。二维轨道稠密，每个矩形内部都能到达，于是得到恰好 $(m+1)^2$ 种词，也都无穷出现。若转角有界部分商，各段长均在 $[c_0/m,C_0/m]$：下界是 $\|q\theta\|\gg1/q$。为证上界取最大的不超过 $m$ 的收敛分母 $q$，它与 $m$ 同量级。前 $q$ 个分点各距其收敛分数的等距网点 $O(1/q)$，网格间隙亦为 $O(1/q)$。两个相同词相隔 $h>0$ 会迫使 $\max_r\|h\theta_r\|\le C_0/m$。[旋转编码与词](https://arxiv.org/abs/math/0106217)

角度有两种选择。

* 在 $\mathrm{Bad}(1,0)\cap\mathrm{Bad}(0,1)\cap\mathrm{Bad}(1/2,1/2)$ 中选点，避开可数多条有理直线。这份三重交集有 Hausdorff 维数二。每个转角有界部分商，且 $\max_r\|h\theta_r\|\ge c_1 h^{-1/2}$ 对所有 $h\ge1$ 成立。相同词的间距因此至少 $cm^2$。这个特定三重交集已有 Pollington–Velani 的结果，亦是后来有限交集定理的特例。[Badziahin–Pollington–Velani 定理 1 和紧随的历史说明](https://annals.math.princeton.edu/wp-content/uploads/annals-v174-n3-p09-p.pdf#page=2)
* 指定 $\theta_1=\sqrt2-1,\theta_2=\sqrt3-1$。两数都有界部分商。由 $1,\theta_1,\theta_2$ 的有理线性无关和 Schmidt 同时逼近定理，对每个 $\nu>0$ 有 $\max_r\|h\theta_r\|\ge c_\nu h^{-1/2-\nu}$。故任何相等词的间距至少 $c'_\nu m^{1/(1/2+\nu)}$。给定 $\varepsilon>0$，选足够小的 $\nu$ 即排除 $h\le m^{2-\varepsilon}$。[Schmidt 的原论文](https://m.mathnet.ru/php/archive.phtml?jrnid=mat&option_lang=eng&paperid=617&wshow=paper)

要证明另一方向的全覆盖，将上述两行统一记作 $\max_r\|h\theta_r\|\ge c_\nu h^{-1/2-\nu}$，在第一行取 $\nu=0$。考察行列式一的实格

$$\Lambda_T=\{(h/T,\sqrt T(h\theta_1-u),\sqrt T(h\theta_2-v)):h,u,v\in\mathbb Z\},\qquad T\ge1.$$

它的最短非零向量的最大范数至少 $c'_\nu T^{-\nu}$。对 $0<|h|\le T$ 用刚才的同时逼近下界，$|h|>T$ 用第一坐标，$h=0$ 用非零整数坐标。Minkowski 第二定理因此给第三逐次极小 $\lambda_3\ll_\nu T^{2\nu}$。由该界取三条独立格向量，以它们生成的子格的基本平行多面体覆盖空间，可知 $\Lambda_T$ 的覆盖半径 $R_T\ll_\nu T^{2\nu}$。在 $(R_T+1,\sqrt T\,s_1,\sqrt T\,s_2)$ 旁取格点，即在最初 $O_\nu(T^{1+2\nu})$ 个正起点内使两相位到预定目标 $(s_1,s_2)$ 的距离同为 $O_\nu(T^{-1/2+2\nu})$。原窗口可以从任何位置开始，将该相位从目标中相减即可。

在第一行取 $T$ 为 $m^2$ 的足够大固定倍数，便可到达每个标签矩形的中心附近 $c_0/(3m)$ 之内。第二行取 $T=m^{2+\varepsilon/2}$，再选 $\nu>0$ 足够小，使 $(2+\varepsilon/2)(1+2\nu)<2+\varepsilon$ 及 $(2+\varepsilon/2)(1/2-2\nu)>1$，即可在任意 $m^{2+\varepsilon}$ 个起点内读齐词库。两种构造对每种合法词都有渐近频率，等于其矩形的面积，介于 $c_0^2/m^2$ 与 $C_0^2/m^2$ 之间。

对固定任一对所选转角，截距到无限词的映射为单射，因为一维分点网格的最大间隙趋零；不同的 $0,1,2,3$ 串也对应不同实数。所以除至多可数个截距组合外，所给小数均超越。指定的 $\sqrt2-1,\sqrt3-1$ 零截距模型的超越性另由 Masser 的 Hecke–Mahler 值定理得到，见[多项式复杂度与代数性](polynomial-complexity-and-algebraicity.md)。上述分离及覆盖均对任意截距成立，没有假设这个十进小数代数。

[Lean 对机械词前缀和、分点标签及双位可解码性的核验](Formal/DecimalBlocks/LocalPrefixComplexity.lean)。格覆盖和引用的丢番图逼近定理按上述书面证明使用。

零截距、两指定二次转角的有限核对如下。使用整数平方根精确计算第 $n+1$ 个机械位 $\operatorname{isqrt}(s(n+1)^2)-\operatorname{isqrt}(sn^2)-1$，其中 $s=2,3$，再逐起点读实际连续词。第二栏取从零开始、尚无首次重复时的起点个数。

| $m$ | 首次重复前的不同起点数 | 首次读齐所需的连续起点数 | $(m+1)^2$ |
|---:|---:|---:|---:|
| 8 | 13 | 788 | 81 |
| 16 | 42 | 2437 | 289 |
| 32 | 98 | 6797 | 1089 |
| 64 | 957 | 35657 | 4225 |
| 128 | 1633 | 125480 | 16641 |
