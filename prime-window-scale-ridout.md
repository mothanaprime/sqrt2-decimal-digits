# 代数无理数在多数十进尺度上远离小分母有理相位

固定实代数无理数 $\alpha$，次数记作 $d$。设 $N=10^k$、$0\le c<1/2$。称尺度 $k$ 在深度 $L>0$ 上有见证，如果存在整数 $0\le i\le N$、$a\in\mathbb Z$、$1\le b\le 10^{cL}$，使

$$
                 |10^i\alpha-a/b|<10^{-L}.                    \tag{1}
$$

**命题。** 对充分大的整数 $K$，一致地对 $1/K\le y\le1$ 有

$$
 \#\{K\le k<2K:\ k\text{ 在 }L=y10^k\text{ 上有见证}\}
             \ll_{\alpha,c} y^{-3}\log(2/y).                   \tag{2}
$$

例如，固定 $C>0$、$0<\theta<1/3$。在自然密度一的尺度 $k$ 上，所有起点 $0\le i\le N$、所有 $1\le b\le N^C$ 和所有整数 $a$ 同时满足 $|10^i\alpha-a/b|\ge 10^{-N/k^\theta}$。在 $K\le k<2K$ 取 $y=(2K)^{-\theta}$ 即可，因 $N^C\le 10^{cyN}$ 对任何固定 $c>0$ 最终成立。相应例外个数为 $O_{\alpha,C,\theta}(K^{3\theta}\log K)$，逐个二进区间相加得到自然密度结论。若直接在 (1) 同时取 $L=N/k^\theta$、$b\le 10^{cL}$，可以按比值接近 1 的有限多个 $k/K$ 子区间使用 (2)，取固定 $c<c'<1/2$ 吸收端点差。

## 约分后仍能确定同一条直线的尺度范围

记 $Q=10^i b$，写 $a/Q=m/v$，其中 $v>0$ 是既约分母。再记 $u=\log_{10}Q$、$T=\log_{10}v$、$B=\log_{10}b$。由 (1) 有

$$
       |\alpha-m/v|<10^{-i-L},\qquad T\le u=i+B.
$$

Liouville 不等式给 $i+L\le dT+C_\alpha$。具体可取 $\alpha$ 的整系数最小多项式 $P$。有 $v^d|P(m/v)|\ge1$，而 $m/v$ 与 $\alpha$ 的距离小于 1，在这个固定区间用 $|P'|$ 的上界即可。结合 $B\le cL$ 得到

$$
       L\le dT+C_\alpha,\qquad T\le u\le dT+C_\alpha,
       \qquad u\le(1+c)N.                                    \tag{3}
$$

由于 $L\ge 10^K/K$，充分大 $K$ 上有 $T\to\infty$ 且 $u\le(d+1)T$，一致于所有见证。这个界允许 $a$ 与 $10^i b$ 有任意大的公因子。

## 逐层固定三个绝对值的权重

选 $\lambda>1$ 使 $A=(1-c)/\lambda-c>0$。按 $V<u\le\lambda V$ 分层，其中 $V=2N\lambda^{-h-1}$，$h=0,1,2,\ldots$。在固定的 $h$ 上，$r=L/V=y\lambda^{h+1}/2$ 与 $k$ 无关。取

$$
       w=\min(1,cr),\qquad \varepsilon=\min(1,Ar).
$$

在这一层，$w+\varepsilon\le(1-c)r/\lambda$，故 $(w+\varepsilon)u\le(1-c)L\le L-B$。若 $cr<1$，则 $B\le crV\le wu$，若 $cr\ge1$ 则 $w=1$。两种情况下都有 $i\ge(1-w)u$。

在 Bugeaud–Evertse 定理 5.1 中取整向量 $(a,Q)$、参数 $\Psi(X,Y)=|Y|$。实位取形式 $X-\alpha Y,Y$，指数分别为 $-(w+\varepsilon),1$。对 $p=2,5$ 取形式 $X,Y$，指数分别为 $0,-(1-w)\log_{10}p$。各地行列式为 1，全体仅有三种形式。实位第一式来自 $|Q\alpha-a|<10^{B-L}$，有限位来自 $|Q|_p\le p^{-i}$。有限位指数非正，实位指数均至多 1，总和为 $-\varepsilon$。所有系数的次数、高度只依赖 $\alpha$。高度条件为 $Q>\max(2H,2^{4/\varepsilon})$。由 (3)，$u\gg_\alpha L$，且 $\varepsilon\gg_c y\ge 1/K$，故所有层一致地超过该门槛。原文 (5.9) 因此给出

$$
        O_\alpha\!\left((1+\varepsilon^{-1})^3
                        \log(2+\varepsilon^{-1})\right)
$$

条有理直线，覆盖这一层中所有尺度的见证。[Bugeaud–Evertse 原文第 8 页，定理 5.1，式 (5.1)–(5.9)](https://irma.math.unistra.fr/~bugeaud/travaux/CugiEv1.pdf#page=8)

在一条产生见证的直线上，$T$ 由其斜率唯一确定。固定该层的 $h$，令 $k_1\le k_2$ 为同线的任意两尺度。由 (3) 和该层两端点，$10^{k_2-k_1}\le (d+1)\lambda$。故一条线在这一层给出 $O_{d,c}(1)$ 个尺度。另一方面，(3) 与 $u\le\lambda V$ 给 $r\ll_{d,c}1$。因此 $\varepsilon\asymp_{d,c}r$ 对全部非空层成立。将线数对 $h$ 作几何级数求和，得到 (2)。

## 高度指数的范围与平方模板

端点 $c=1/2$ 已经允许 $\sqrt2$ 在**每个尺度**都有见证。令 $u_0=1+\sqrt2$，固定 $y=2\log_{10}u_0\in(1/2,1)$，取 $L=yN$、$X=u_0^N=10^{L/2}$。对 $k\ge1$，$N$ 为偶数。写 $u_0^{N+1}=P+Q\sqrt2$，其中 $P,Q$ 为正整数。取共轭得

$$
 P-Q\sqrt2=-(u_0X)^{-1},\qquad
 Q=\frac{u_0X+(u_0X)^{-1}}{u_0+u_0^{-1}}.
$$

因为 $X>1$，分子的第二项小于 $X/u_0$，故 $Q<X$。另一方面 $u_0^2>u_0+u_0^{-1}=2\sqrt2$，所以 $Q>X/u_0$。由此

$$
        |\sqrt2-P/Q|=(u_0XQ)^{-1}<X^{-2}=10^{-L},\qquad Q<10^{L/2}.
$$

这给出 $i=0,a=P,b=Q$ 的端点见证，同时也适用于任何 $c>1/2$。

多项式高度平方模板如果在单一起点强制深度 $N/k^\theta$（$\theta<1/3$）的逼近，就受 (2) 控制。同一尺度可以有许多短模板。特别是长度 $O(N/k)$ 的拼接落在上述深度以下，这项估计仍允许它们出现。[原来的短滞后游程界](short-lag-quadratic.md)

[Lean 模块](Formal/DecimalBlocks/PrimeWindowScaleRidout.lean)核验把相位误差转换成固定斜率误差的恒等式、(3) 的两个线性高度界、逐层权重的两项不等式、同线两尺度的比值界，以及从整数递推生成端点 Pell 分子分母并证明其严格误差界。Liouville 不等式的代入、子空间定理与最后的尺度计数在本文中证明。
