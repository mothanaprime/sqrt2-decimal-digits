# 固定代数数的联合词库下界与定向 7 的检验

令 $U_\alpha(k,k)$ 为 $\alpha,2\alpha,\ldots,2^k\alpha$ 的十进制 $k$ 位词合并后的种数。对任何固定实代数无理数 $\alpha$，有

$$ U_\alpha(k,k)/k^2\longrightarrow\infty. \tag{1} $$

固定 $0<\theta<1/3$，取整数 $d\to\infty$、$N=10^d$、$k=\lfloor N/d^\theta\rfloor$。在自然密度为 1 的 **$d$** 上，还有

$$ U_\alpha(k,k)\gg_{\alpha,\theta} k^2(\log k)^\theta . \tag{2} $$

两项均适用于 $\sqrt2$ 及 $\sqrt2-7/9$。下界计算的是联合词库的总数，允许这些词集中在远离给定目标的地方。

## 任意固定比例的起点范围

设 $u=2^j10^n$。若两个 $k$ 位词相同，则有整数 $a$ 使 $|a-\alpha(u-v)|<10^{-k}$。不同 $(j,n)$ 给出不同整数，因为 $v_5(u)=n$ 且 $v_2(u)=n+j$。对任意固定 $A>0$，限制 $j\le k$、$n\le Ak$，则在充分大的 $k$，这些词两两不同。理由是 $u,v$ 为正整数且只含素因子 2、5，有 $|u||u|_2|u|_5=1$；原先的[有限项稀疏分母证明](pell-modular-counts.md)可原样对 $u-v\ne0$ 用。具体地，在包含无穷多反例的最小有理子空间上，从 $u,v$ 选最大独立坐标，再视需要加 $a$。实位以 $a-\alpha(u-v)$ 替掉 $a$（若未选 $a$ 则替掉系数非零的一项），有限位保留坐标。局部乘积至多 $10^{-k}$，高度至多 $10^{O_A(k)}$。多处子空间定理与最小性矛盾，一维情形由非零固定线性式的整数倍不能趋零直接排除。因为 $A$ 可任取，得到 (1)。[Schlickewei 原文](https://www.numdam.org/item/CM_1992__82_3_245_0/)

## 对数增益

考察 $D\le d<2D$，令 $y=D^{-\theta}$。只用 $N/2\le n\le N$、$0\le j\le k$，约有 $Nk$ 个不同 $u$；特别地 $k\asymp_\theta yN$。以下对数为十进对数。对一对碰撞 $(a,u,v)$，置 $W=k+\log u+\log v\asymp N$、$T=10^{6W}$。在无穷位依次取形式 $a-\alpha(u-v),u,v$，指数上界为 $(-k,\log u,\log v)$；在 $p=2,5$ 处取原坐标，指数为 $(0,-U_p,-V_p)$，其中 $U_p=v_p(u)\log p$，$V_p$ 类似。其余有限位均用原坐标和零权。在固定正规闭包的每个无穷位选择相应共轭使其仍读取指定实数 $\alpha$，并在各处乘局部次数比。局部行列式为 1。每行中心化后除以 $6W$ 为权，行内极差至多 $W$，形式固定且全体局部最大权之和至多 $3/6$。三处均值和恰好为 $-k/3$，故扭曲高度至多 $10^{-k/3}$。

所有归一化指数由 $z=(U_2,U_5,V_2,V_5)/W$ 的固定仿射函数给出，因 $k/W=1-\sum z_i$。设 $s=n/(n+n')$，$c_p=\log p$。有 $\log u=n+O(k)$，$U_2=c_2(n+j)$，$U_5=c_5n$，$v$ 同理。因此 $z$ 在直线段 $(c_2s,c_5s,c_2(1-s),c_5(1-s))$ 的 $O(y)$ 邻域内。把该邻域切成边长 $c y$ 的盒子，$c>0$ 是充分小的固定数。只需 $O(y^{-1})$ 个非空盒；每盒取一组实际权作代表，三处的总误差至多 $k/6$。于是可在全盒使用 $H_{\mathcal L,\mathbf c,T}\le T^{-c' y}$，其中 $c'>0$ 固定。

Evertse–Ferretti 定理 2.3 对每组固定权给 $O(y^{-2}\log(2/y))$ 个区间 $[T_i,T_i^\omega]$，其中 $\omega=O(1/y)$，允许一个例外真子空间。初始区间的对数高度门槛为 $O_\alpha(1/y+1)$，由 $W\asymp 10^d$ 排除。每个区间内 $W$ 之比至多 $\omega$，故只涉及 $O(\log(2/y))$ 个 $d$。命题 17.5 保证所有例外子空间只在固定有限集合内变化。由此，除 $O(y^{-3}\log^2(2/y))=o(D)$ 个 $d$ 外，全部碰撞都在这固定有限组空间内。[Evertse–Ferretti，定理 2.3 及命题 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf)

对每个例外空间，其有理点服从某条固定非零有理关系。若关系不含 $a$，便得到固定比 $u/v$。若有 $a=r u+s v$，则 $|\lambda u+\mu v|<10^{-k}$，其中 $\lambda=r-\alpha,\ \mu=s+\alpha$ 均非零。由 $u,v\to\infty$ 得 $u\asymp v$。对 $(u,v)$ 在实位取 $(\lambda u+\mu v,v)$，在两有限位取原坐标，局部乘积等于 $|\lambda u+\mu v|/u\le1/u$，而坐标高度 $\asymp u$。定性子空间定理使这些点落在有限条有理直线。每条直线上原线性式是固定常数的整数倍；常数若为零，则 $a=\alpha(u-v)$，与 $u\ne v$、$a\in\mathbb Z$ 矛盾。因此这类平面在大尺度上不给任何碰撞。余下所有同词对只可能具有有限多种比 $u/v$。固定一个词和代表 $v$，其余每个 $u$ 由该比唯一决定，每个词的重数有统一常数上界。这证明 (2)。

## 逼近 $7/9$ 时，联合轨道要多精确？

设 $\beta=x-7/9$，并以 $\|t\|$ 记到最近整数的距离。由 $10^m\cdot7/9\equiv7/9\pmod1$ 得

$$ \|10^{n+j}x-7/9\|=\|5^j2^j10^n\beta\|\le 5^j\|2^j10^n\beta\|. \tag{3} $$

若右端沿 $n+j\to\infty$ 无穷次小于 $1/45$，就得到原数无穷多个 7。只想检验数字 7 时，圆心可以取 $3/4$，因 $5^j\equiv1\pmod4$，若 $5^j\|2^j10^n x-3/4\|<1/20$，则 $\{10^{n+j}x\}\in(0.7,0.8)$。严格不等式方便处理边界。

已有一个显式 $x=2(10^{-2}+\sum_{r\ge0}10^{-(5\cdot2^r-1)})$，满足 $|x-p/q|\ge1/(206q^2)$。各尾均在 $[0,2/9]$，且有尾趋于零，因此由 (3)

$$\inf_{n,j\ge0}5^j\|2^j10^n(x-7/9)\|=2/9.$$

这个 $\beta$ 自身满足 $|\beta-p/q|\ge1/(16686 q^2)$，因为平移后的分母可取 $9q$。因此 Bourgain–Lindenstrauss–Michel–Venkatesh 定理 1.8 适用，给 $0\le j,n\le t$ 的真实联合轨道以 $(\log\log t)^{-\kappa}$ 的半径稠密。这个例子同时保有该定量稠密性和加权距离的正下界。对固定 $\sqrt2$，(1)–(2) 仍欠关于这些词落在何处的控制。[显式数及其连分数证明](badly-approximable-tail.md) · [BLMV 定理 1.8](https://math.huji.ac.il/~elon/Publications/Effective_Furst.pdf#page=3)

[Lean 模块](Formal/DecimalBlocks/JointWordSeparation.lean)核验了由有限比值清单得到的词数下界，以及从加权返回直接读出原数第 $n+j+1$ 位为 7。子空间定理、参数网格和密度一估计使用上文书面证明。
