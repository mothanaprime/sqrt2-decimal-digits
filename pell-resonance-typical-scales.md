# 典型十进尺度上的多项式短窗与连续好尺度

令 $D=10^N$，$X_N$ 表示 $x,2x,\ldots,34x$ 的前 $N$ 位全部没有 7，$Z_N(x)$ 计 $35x$ 的前 $N$ 位中有几个 7。取固定 $\alpha=\sqrt2$，记 $\varphi=(1+\sqrt5)/2$。同轮的秩一倍频证明在每个充分大的 $N$ 上把窗口压到 $D/N^a$，相对误差为 $O(\exp(-c\log N/\log\log N))$。下面按尺度平均，在典型尺度上将这一误差改进为 $O(N^{-b})$，并在每个足够长的尺度段内控制例外数量。两处容许的 $a$ 均为某个正数，比较时可取其较小值。[所有尺度的定理](polynomial-short-window-law.md)

**定理。** 给定 $0<\tau\le1$、$0<\epsilon<1/2$，存在 $a,b>0$ 和一个固定的坏尺度集合 $\mathcal E$。对每个充分大的整数 $Y$ 以及 $Y^\tau\le H\le Y$，有
$$
 \#(\mathcal E\cap[Y,Y+H])\ll_{\tau,\epsilon} H^{1/2+\epsilon}. \tag{1}
$$
对所有充分大的 $N\notin\mathcal E$、任意非负整数 $M$、$T\ge 10^N/N^a$，取 $x_k=\{k\sqrt2\}$，则
$$
 \#\{M<k\le M+T:x_k\in X_N\}
 =T|X_N|+O\big((T/D)\varphi^N N^{-b}\big).
$$
对每个 $j\in\mathbb Z$，同样有
$$
 \#\{M<k\le M+T:x_k\in X_N,\ Z_N(x_k)=j\}
 =T|X_N\cap\{Z_N=j\}|+
 O\big((T/D)\varphi^N N^{-b}/\sqrt N\big).
$$
因此长 $T$ 的每个乘数窗口都能命中，且保持原来的条件中心极限与逐格局部极限。在 $[Y,Y+H]$ 中至多 $O(H^{1/2+\epsilon})$ 个坏点分割了其余尺度，至少有一段长 $\gg H^{1/2-\epsilon}$ 的**连续**好尺度。此处 $N^{-a}$ 指词长的固定负幂。相对于柱宽倒数 $D$ 的固定幂次节省仍是不同的问题。

## 少数活动位置给出少数余数

固定一个正整数 $d$，本问题用 $d=18$。记 $\eta=1/202$。取小常数 $\kappa,c_0>0$，将 $N$ 列入 $\mathcal E$ 的条件是存在一个非零频率 $q$ 满足
$$ |q|\le DN^\kappa,\quad D\|q\sqrt2\|\le N^\kappa,\quad
 \#\{1\le h\le\lfloor N/2\rfloor:\|dq/100^h\|>\eta\}<c_0\log N . \tag{2}
$$
换号后可以取 $q>0$。在给定的 $[Y,Y+H]$ 中令 $R=(2Y)^\kappa$，$m=\lfloor\log_{25} H\rfloor$。有 $H/25<5^{2m}\le H$，且 $m\gg\tau\log Y$。若 (2) 发生，取 $c_0$ 足够小，则在前 $m$ 个位置中至多有 $\delta m$ 个活动位置。这里 $\delta>0$ 可以预先取得任意小。

取 $r_h$ 为 $dq/100^h$ 的最近整数，$r_0=dq$。数 $r_{h-1}-100r_h$ 绝对值至多 50（它是绝对值至多 $50.5$ 的整数）。相邻两次到整数的距离均至多 $\eta$ 时，这个整数为零。望远镜相加得
$$
 dq\equiv\sum_{h=1}^m (r_{h-1}-100r_h)100^{h-1}\pmod{100^m}.
$$
非零项至多 $2\delta m$ 个。因每项的系数至多有 100 个非零选择，可能的 $dq\bmod100^m$ 的总数至多
$$
 \sum_{j\le 2\delta m}\binom mj101^j
 \le \big(s^{-2\delta}(1+101s)\big)^m\qquad (0<s<1).
$$
对任意 $\xi>0$，先选 $s$ 小，再选 $\delta$ 小，使括号小于 $25^\xi$。因此 $dq\bmod5^{2m}$ 也只有 $O(H^\xi)$ 个可能，继而 $q\bmod5^{2m}$ 至多有 $O_d(H^\xi)$ 个可能。这里只用了模 $100^m$ 的信息往因子 $5^{2m}$ 上投影。比如 $2\delta=1/64,s=1/4096$ 时得到上界 $H^{1/16}$。[带符号展开](Formal/DecimalBlocks/PellResonanceDigits.lean)

## 用 Pell 单位计频率

取 $p$ 是距 $q\sqrt2$ 最近的整数。范数非零给 $D/(4R)\le q\le DR$、$1\le |p^2-2q^2|\ll R^2$。令 $U=3+2\sqrt2$，按前一轮的归约写
$$ p+q\sqrt2=\gamma U^r,\qquad
 \sqrt{|p^2-2q^2|}\le\gamma<U\sqrt{|p^2-2q^2|}.$$
则 $\gamma=A+C\sqrt2$ 的两个整数坐标均为 $O(R)$，且 $r=N\log10/\log U+O(\log(2R))$。在 $[Y,Y+H]$ 上，可能的 $r$ 落在同一个长 $O(H+\log R)=O(H)$ 的区间。给定 $(\gamma,r)$ 后 $q$ 已定，$D/(4R)\le q\le DR$ 又只允许 $O(1+\log R)$ 个尺度 $N$。

令 $v$ 是同时整除 $A,C$ 的 5 的最高指数，写 $\gamma=5^v\gamma_0$。由于 2 在模 5 下不是平方，$\mathrm{Norm}(\gamma_0)$ 与 5 互素。因此乘 $\gamma_0$ 在 $(\mathbb Z/5^k)[\sqrt2]$ 中可逆。取 $\kappa$ 足够小使 $v<2m$，写 $k=2m-v$。若固定 $q\bmod5^{2m}$ 的余数可以出现，则 $q'=q/5^v\bmod5^k$ 也已确定。$p'=p/5^v$ 必须满足
$$ (p')^2\equiv \mathrm{Norm}(\gamma_0)+2(q')^2\pmod {5^k}.$$
对任一右侧常数，该同余至多有 $O(5^{k/2})$ 个解。事实上若 $x,y$ 都是解，$5^k\mid(x-y)(x+y)$，故 $x\equiv\pm y\bmod 5^{\lceil k/2\rceil}$。每个类至多有 $5^{\lfloor k/2\rfloor}$ 个提升。经乘 $\gamma_0^{-1}$，$U^r\bmod 5^k$ 也只可能取上述数量的不同值。

$U\bmod5^k$ 的阶为 $6\cdot5^{k-1}$。模 5 下直接算得阶 6，且 $U^6=19601+13860\sqrt2=1+5h$，$h\not\equiv0\bmod5$。对 $V=1+5^s h'$、$s\ge1$ 且 $h'\not\equiv0\bmod5$，二项展开给 $V^5=1+5^{s+1}h''$ 且 $h''\equiv h'\bmod5$，对素于 5 的幂 $j$ 则 $(V^j-1)/5^s\equiv jh'\bmod5$。迭代便证得阶公式。[项目中的 Pell 估值](prime-stride-arithmetic.md) · [Sanna 的 Lucas 数列估值](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf)

因此固定 $\gamma,q\bmod5^{2m}$ 后，可能的 $r$ 至多有
$$
 O\big(5^{k/2}(1+H/5^k)\big)=O(\sqrt H\,5^{v/2}).
$$
每个 $v$ 对应的 $\gamma$ 至多有 $O((R/5^v)^2)$ 个（非零的 $\gamma$ 使 $5^v\ll R$）。连同余数数目及尺度重数，坏尺度总数至多
$$
 O_d\left(H^{1/2+\xi}R^2(1+\log R)\right). \tag{3}
$$
先取 $\xi<\epsilon/3$，再取 $0<\kappa<\tau\epsilon/10$，用 $H\ge Y^\tau$ 即得 (1)。定义 (2) 时的阈值对所有允许的 $Y,H$ 都相同，所以 (1) 对一个固定集合成立。

## 从数字变化回到短窗口

对 $N\notin\mathcal E$，对偶格中盒宽 $N^\kappa$ 以内的每个非零频率都有 $\ge c_0\log N$ 个活动位置。此前的 17 状态路径证明由相邻相位之差 $18q/10^{2h}$ 抽取互不干扰的 $000/020$ 替换，故在每个终点得到
$$|B_f(q,t)|\ll\varphi^N N^{-c_1}\exp(-cN\|9t\|^2),\quad c_1>0.$$
具体地，去掉核心段外位置达到活动数四分之一的路径，其总权已少一个 $N$ 的固定幂。对其余路径，活动数的固定比例仍在核心内部，独立的块相消给第二个固定幂。相邻相位的另一条线性组合给高斯衰减。取 $a>0$ 使 $6a<\kappa,12a<c_1$，对照[短窗口定理的平滑证明](short-window-avoidance-law.md)。将其中 $e^{-a S_N}$ 换为 $N^{-a}$，对偶盒改为 $N^{6a}$，盒内误差因子 $O(N^{12a-c_1})$，取八阶衰减的盒外误差因子 $O(N^{-20a})$，平滑端点误差 $O(N^{-a})$。在 $t$ 上积分给单个 $j$ 的额外因子 $N^{-1/2}$。这就证明了总量和逐格估计。论证只在 $N$ 上排除例外，对同一好尺度上的每个真实窗口起点均有效。

[本轮 Lean 模块](Formal/DecimalBlocks/TypicalPellFrequencies.lean)核验任意素数的平方根二余类引理、两个余类的代表个数界、模 5 的范数非退化、显式的有符号数字加权计数常数及文末二倍单位的低位整除恒等式。单位轨道的周期计数和逐尺度推论采用上面的书面证明。

## 其他实二次域、进制及指定词

设 $b\ge3$、$w$ 是一个固定 $b$ 进制词，$A_N(w)$ 是长 $N$ 的所有词中避开 $w$ 的数目。对每个固定实二次无理数 $\alpha$，同样存在满足 (1) 的例外集和 $a,b_0>0$，使在其他所有大尺度上，对任何 $T\ge b^N/N^a$、任何起点，
$$
 \#\{M<k\le M+T:\,k\alpha\text{ 前 }N\text{ 位避开 }w\}
 = T\frac{A_N(w)}{b^N}\big(1+O(N^{-b_0})\big).
$$
每个目标的常数和坏集可依赖于 $w,b,\alpha,\tau,\epsilon$。前 34 个乘数与第 35 倍标记的问题维持十进制、仅改用任一固定实二次无理旋转时，两条计数式也成立。

为验证所需算术，将 (2) 的 $100$ 改为任一固定整数 $B\ge2$，$D=b^N$，$\eta=1/[2(B+1)]$。任取素数 $l\mid B$，写 $e=v_l(B)$、$m=\lfloor\log H/(e\log l)\rfloor$、$P=l^{em}\asymp H$。同一带符号数字计数给 $q\bmod P$ 至多 $O_{B,d}(H^\xi)$ 种可能。取二次数域 $K$ 的整数基 $1,\omega$、正的范数一非平凡单位 $U>1$ 和固定整数 $A>0$ 使 $A\alpha\in\mathcal O_K$。用 $\theta=A(p-q\alpha')$ 或其相反数归约，使 $\theta>0$。因 $\theta'$ 很小，$|\theta|\asymp_\alpha q$、$1\le|\mathrm{Norm}(\theta)|\ll_\alpha R^2$。$\theta$ 的 $\omega$ 坐标是 $q$ 的一个固定整数倍。依旧有 $\theta=\gamma U^r$、$O_\alpha(R^2)$ 个可能的 $\gamma$ 和局部长度 $O_\alpha(H)$ 的指数区间。

固定 $q\bmod P$ 给定 $\theta=y+x\omega$ 的 $x\bmod P$。它的范数 $n=\mathrm{Norm}(\gamma)$ 确定，故
$$
 (2y+x\operatorname{Tr}\omega)^2\equiv
 4n + x^2((\operatorname{Tr}\omega)^2-4\operatorname{Norm}\omega)\pmod P .
$$
前述二余类论证对任意素数 $l$ 有效。即使 $l=2$，给定 $2y\bmod P$ 也只增加至多两个可能。因此最多有 $O(\sqrt P)$ 个可能的 $\theta\bmod P$。乘以 $\gamma$ 是整数矩阵，行列式为 $\mathrm{Norm}(\gamma)\ne0$。由整数 Smith 标准形，其模 $P$ 的核大小至多 $|\mathrm{Norm}(\gamma)|\ll R^2$。

最后，$U$ 模 $P$ 的阶 $\gg_{K,U,l}P$。选固定正整数 $j$ 使 $U^j\equiv1\bmod l^2\mathcal O_K$，并写 $U^j=1+l^s h$、$s\ge2$ 且 $h\notin l\mathcal O_K$。这样的有限 $s$ 存在，因为 $U$ 不是单位根。二项式提升给 $v_l(U^{jn}-1)=s+v_l(n)$，这里的 $v_l$ 指两个整数坐标的共同整除指数。对 $l=2$，条件 $s\ge2$ 也保证一阶项在除以 $2^{s+1}$ 后是唯一的奇坐标来源。由此模 $l^k$ 的 $U^j$ 至少有 $l^{k-s}$ 阶。每个可行的 $U^r\bmod P$ 在长 $O(H)$ 的指数区间只出现 $O(1)$ 次。所有尺度的例外数合计至多 $O(H^{1/2+\xi}R^4(1+\log R))$；缩小 $\kappa$ 后仍为 (1)。任意指定字串可用[两种合法填法的分块估计](short-window-avoidance-law.md#任意固定字串也可得到短窗口渐近式)完成已述计数。这个尺度平均方法不需要关于单一 Pell 序列在全部位置数位分布的假设。

## 只检查最末这些数字确实会留下例外

仍取 $H=Y$，$m=\lfloor\log_{25}Y\rfloor$ 及 $d=18$。在 $[Y,2Y]$ 中有
$$ \gg Y^{1-\log_{25}10} $$
个不同尺度，每个都有一个真正的非零对偶频率 $q$，满足 $q\le10D$、$D\|q\sqrt2\|\le2$，但前 $m$ 项 $\|18q/100^j\|$ 中恰好只有一项超过 $1/202$。因而单用上面选择的 $m$ 个最低百进位，不能把 (1) 的例外个数降为有界常数。这里没有推出这些尺度的**实际**短窗计数失败；更高位仍可能产生足够相消。

具体地，写 $U^s=A_s+B_s\sqrt2$。取 $s$ 为 $3\cdot10^m$ 的倍数，则上述 Pell 估值给 $10^m\mid B_s$，故 $A_{2s}=1+4B_s^2\equiv1\bmod100^m$。置 $q=A_{2s}$、$p=2B_{2s}$，则 $q\sqrt2-p=\sqrt2 U^{-2s}$。取 $N=\lfloor\log_{10}q\rfloor$ 恰得所称的对偶盒约束。$18q\bmod100^m=18$ 对 $j=1$ 的距离为 $0.18$，对 $j\ge2$ 至多为 $0.0018$。有 $\log_{10}q=2s\log_{10}U-\log_{10}2+O(U^{-4s})$；让 $s$ 遍历一个长 $\asymp Y$ 区间内的上述倍数，就得到 $\gg Y/10^m$ 个不同 $N\in[Y,2Y]$。若仅看 $m=\lfloor\log_{100}Y\rfloor$ 位，同一构造已有 $\gg\sqrt Y$ 个尺度落在该末位障碍里。
