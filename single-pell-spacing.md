# 单次 Pell 回返的见证间距与范数因子

记 $h=\lfloor n/3\rfloor$，$N=n+h$，$1\le d\le h$，$B=10^I+10^d-1$。命中指存在 $u\in\mathbb Z$ 使 $|u-B\sqrt2|\le27\,10^{-N}$。不同 $(I,d,u)$ 只计一次。[已有的词复杂度转移](word-triple-fibres.md)说明，无穷多尺度上 $n^{0.011}$ 个不同 $d$ 即足以排除 $p(n)=O(n^{1.01})$。以下三个结论描述这样的见证须满足的算术条件，尚未给出它们的存在性。

## 两个晚起点的距离

若 $(I,d)$ 和 $(I+s,e)$ 在同一尺度命中，消去 $10^I$ 得
$$q=10^s(10^d-1)-(10^e-1),\qquad \|q\sqrt2\|\le27(10^s+1)10^{-N}.$$
$s>0$ 时 $q\equiv1\pmod {10}$。$s=0$ 但 $e\ne d$ 时 $q=10^d-10^e\ne0$。因此对任意固定 $\varepsilon>0$，充分大 $n$ 时不同命中的起点必相距 $s>(1-\varepsilon)N$。事实上在相反假设下，$q$ 至多含四个有符号的十进幂，最高指数 $s+d=O(n)$ 或 $e=O(n)$，而上式给指数小的误差。这与[稀疏频率分离](pell-modular-counts.md)矛盾。该结论对任意实代数无理数都成立。它允许同一个 $d$ 多次出现，也使得固定 $I$ 的不同 $d$ 在大尺度互斥。

对 $\sqrt2$，只靠非零整数范数就有有效检验 $10^N\le108|q|(10^s+1)$，对所有不同的命中适用。$|q|\le10^{s+h}$，故 $s\ge(n-\log_{10}216)/2$。在任意长 $L$ 的时间区间内，至多有 $1+L/((1-\varepsilon)N)$ 个见证。为 $R$ 个不同滞后各取一个见证，则最大与最小起点之差至少为 $(R-1)(1-\varepsilon)N$。

## 一条 Pell 单位轨道的绝对容量

设 $I,d\ge1$，$u\ne0$，$z=u+B\sqrt2$，$\bar z=u-B\sqrt2$，$c=2\sqrt2$。每个这样的整数三元组都给出
$$-z/c+\bar z/c+10^I+10^d=1. \tag{1}$$
任一非空子和都不能为零。乘 $c$ 后，只包含一个共轭项时，其有理分量为 $\pm u$；不含共轭项时，子和是正十幂的和；两项都包含时，若某个十幂被省去，则要求被省去的十幂之和等于 1，若都保留则总和等于 $c$。条件 $I,d\ge1$ 与 $u\ne0$ 对充分大尺度的所有实际命中成立。

固定 $\gamma\in\mathbb Q(\sqrt2)^\times$ 和秩 $r$ 的乘法子群 $G\subset\mathbb Q(\sqrt2)^\times$。若要求 $z\in\gamma G$，则 (1) 将 $\gamma,\bar\gamma$ 吸入系数后，四元组落在秩至多 $r+2$ 的群中。群元素形如 $(w,\bar w,10^a,10^b)$，$w\in G$。四元组确定原有序三元组 $(I,d,u)$。Evertse–Schlickewei–Schmidt 定理 1.1 遂给出对全部尺度、所有大小的统一计数
$$\#\{(I,d,u):z\in\gamma G\}\le\exp\!\big(24^{12}(r+3)\big).\tag{2}$$
特别地，实二次域的全单位群秩为 1，每个 Pell 单位轨道至多产生绝对常数 $C=\exp(4\cdot24^{12})$ 个见证。因此如在一个尺度有 $R$ 个不同的 $d$，就要用到至少 $R/C$ 个不同的主理想 $(z)$。该常数只用于渐近排除单轨道的构造。式 (2) 对任意 $u\ne0$ 已成立，无需预先限制误差。[Evertse、Schlickewei、Schmidt 原文，定理 1.1](https://arxiv.org/pdf/math/0409604)

如果某批 $R$ 个见证的全部非零范数 $D=u^2-2B^2$ 只涉及同一个 $s$ 元有理素数集合，可取 $G$ 为这些素数上方的 $S$-单位群，秩至多 $1+2s$。于是 $\log R\le24^{12}(2s+4)$。该集合甚至可以看完整批数据以后选定。对真正满足 $R\ge n^{0.011}$ 的尺度，范数合计必有 $\Omega(\log n)$ 个不同素因子。

## 每个见证的范数几乎全部在固定素数池之外

给定任意**固定**的有限素数集 $S$，记 $D_S=\prod_{p\in S}p^{v_p(|D|)}$。对原题的所有命中，当 $n\to\infty$ 时一致有
$$-\log|u-B\sqrt2|+\log D_S=o(I),\qquad \log|D|=(\log10+o(1))I.\tag{3}$$
因此 $\log D_S/\log|D|\to0$。这里无需假设 $u,B$ 互素。特别地，即便命中存在，任何固定素数池都只提供其范数对数中趋于零的份额。这里 $S$ 不随 $n$ 改变；(2) 对可变池给出的是另一种关于不同见证数的估计。

**证明。** 已有[稀疏频率引理](pell-modular-counts.md)先给 $I/n\to\infty$；否则沿一列有 $I=O(n)$，非零整数 $10^I+10^d-1$ 的指数精度命中即与引理冲突。置 $X=10^I,Y=10^d$，则 $Y/X\to0$，$u/X\to\sqrt2$。将 $2,5$ 加入 $S$。对本原整数向量 $(u,X,Y,1)$，其高度 $H\asymp X$。在实处取线性形式
$$(u-\sqrt2(X+Y-w),\ X,\ Y,\ w),$$
在各 $p\in S$ 取
$$(u-\sqrt2(X+Y-w),\ u+\sqrt2(X+Y-w),\ X,\ Y),$$
其中 $w$ 在见证向量上取 1。每处四个形式线性无关。有限处可取任意位于 $\overline{\mathbb Q}_p$ 的平方根；两个共轭形式之积是整数 $D$。十幂 $X,Y$ 的有限处乘积正好抵消无穷处的 $XY$。所有局部绝对值的总乘积就等于 $|u-B\sqrt2|/D_S$。

若式 (3) 第一项的和沿某列大于 $\epsilon I$，乘积就小于 $H^{-\delta}$，其中某个 $\delta>0$ 固定。多处子空间定理将整数向量限制在有限个真子空间中；对有理向量可取有理子空间。先在 $d\to\infty$ 的子列考虑一个反复出现的有理关系 $a u+bX+cY+e=0$。除以 $X$ 取极限给 $a\sqrt2+b=0$，故 $a=b=0$，再由 $Y\to\infty$ 得 $c=e=0$，矛盾。

另一种可能是沿子列 $d=d_0$ 固定。取 $c_0=10^{d_0}-1\ne0$，对三维向量 $(u,X,1)$ 在实处取 $(u-\sqrt2(X+c_0w),X,w)$，有限处取 $(u-\sqrt2(X+c_0w),u+\sqrt2(X+c_0w),X)$。仍然独立，乘积公式相同；此时 $u/X\to\sqrt2$ 直接排除任何反复出现的有理关系。得到式 (3) 首式，第二式由 $|D|=|u+B\sqrt2|\,|u-B\sqrt2|$ 以及 $u+B\sqrt2\sim 2\sqrt2 X$ 得到。[Schlickewei，多处子空间定理](https://www.numdam.org/item/CM_1992__82_3_245_0/)

[Lean 模块](Formal/DecimalBlocks/SinglePellSpacing.lean)检验任意两次真实数值命中的消元、非零频率、有效二次范数间距、S-单位方程的选项非退化、有限处两共轭形式的乘积恒等式与公共核。乘法群方程计数、多处子空间定理及其渐近应用采用上述书面证明。

## 可随晚起点增长的素数截断

还有一个有效但较弱的池外质量下界。对任意固定 $0<\eta<1$，可取有效常数 $c_\eta>0$。若 $I\ge2d$ 足够大，$|u-B\sqrt2|\le1$，置
$$Y=c_\eta\frac{\log I\,\log\log I}{\log\log\log I},\qquad R=\prod_{p>Y}p^{v_p(|D|)},$$
则 $\log R\ge I^{1-\eta}$。它应用于原题每个充分大的命中。此处只用到了平方根及分母的稀疏形状，有限处同时覆盖非既约见证。较低精度也能推得这个结论。

沿用[移位范数的对数形式方法](shifted-norm-rough-part.md)。令 $z=u+B\sqrt2>0$。在主理想环 $\mathbb Z[\sqrt2]$ 分解 $(z)$，将 $p>Y$ 的素理想合并为一个范数 $R$ 的理想。对该理想及各保留的小素理想，范数若为 $M$，选取生成元 $\gamma$，用符号和基本单位 $1+\sqrt2$ 的整数次幂调节到 $\sqrt M\le\gamma<(1+\sqrt2)\sqrt M$。此生成元及其共轭的绝对值都是 $O(\sqrt M)$，故对数高度为 $O(1+\log M)$。每个有理素数至多给出两个小素理想，理想范数至多 $p^2$。$|D|\ll10^I$，因此这些素理想的指数之和及单位指数都为 $O(I)$；后者由上述平衡的生成元及 $z\asymp10^I$ 得到。

对
$$\Lambda=\frac z{2\sqrt2\,10^I}-1$$
有 $0<|\Lambda|\ll10^{d-I}$。若为零则 $u=\sqrt2(10^I-10^d+1)$ 与非零整数乘子相矛盾。将分解中的元素以及固定底数 $2\sqrt2,10$ 代入 Matveev 的实数乘积估计。写 $T=\{p\le Y:p\mid D\}$、$t=|T|$，全体可变小素生成元至多 $2t$ 个，池外生成元的修正高度为 $O(1+\log R)$。在次数固定为 2 时，定理对底数数目的依赖是单指数乘固定次幂，可将它以及各高度中的绝对常数吸收到 $C^{t+1}$。由此得
$$I-d\ll C^{t+1}(1+\log I)(1+\log R)\prod_{p\in T}(1+\log p)^2.$$
利用 $t\le\pi(Y)\ll Y/\log Y$，右侧不含 $1+\log R$ 的因子取对数至多 $O(\log\log I+Y\log\log Y/\log Y)$。取 $c_\eta$ 足够小使该因子至多 $I^{\eta/2}$，再用 $I-d\ge I/2$ 就给出结论。[Lean 中的实数误差界](Formal/DecimalBlocks/SinglePellSpacing.lean)直接证明 $0<\Lambda\le 10^{d-I}$。对数形式估计及理想分解使用书面证明。[Matveev 原文](https://www.mathnet.ru/eng/im314) · [Bugeaud、Mignotte、Siksek 定理 9.4 的实数版本](https://samirsiksek.github.io/siksek.github.io/papers/fibannalsfinal.pdf)
