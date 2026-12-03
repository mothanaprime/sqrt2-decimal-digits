# 真实截断分子的乘法阶在典型尺度上至少为 n log log n 量级

设 $\alpha>0$ 为固定实代数无理数，$T=10^n$，$P=\lfloor T\alpha\rfloor$。对任意整数平移 $c$ 记
\[
 D=P+c,\qquad q=D/(2^{v_2(D)}5^{v_5(D)}).
\]
只讨论充分大、$D>0$ 的情形。除标明底数外，$\log$ 为自然对数。令 $m=\lfloor\log_2 n\rfloor$。

## 定理

固定 $\varepsilon>0$。除去自然密度零的一组 **编号 $m$**，对每个剩余的充分大 $m$，同时对 $2^m\le n<2^{m+1}$ 全部成立。令
\[
 k=\left\lfloor\frac{\log m-(14+\varepsilon)\log\log m}{\log4}\right\rfloor,\qquad
 L=k+3,\qquad \sigma=10^{-5}.
\]
则对 $|c|\le T^{\sigma/L^2}$，
\[
 \boxed{\operatorname{ord}_{q}(10)>kn.}                                      \tag{1}
\]
更强地，对 $0\le h\le kn$，$0<|a|,|b|\le T^{\sigma/L}$ 的整数，若 $a10^h-b\ne0$，则
\[
 \gcd(q,a10^h-b)\le q\,T^{-\sigma/L}.                                         \tag{2}
\]
因此即使再从 $q$ 除去小于 $T^{\sigma/L}$ 的任意因子，剩余模数的阶也超过 $kn$。在其任一单位乘十轨道上，长 $kn+1$ 的时间窗内，有符号小余数（绝对值至多 $T^{\sigma/L}$）只能构成一段连续的普通整数乘十链。确实，两次小余数之间必有整数等式，且中间各项也小。

取 $c=0$，沿上述好尺度，阶除以 $n\log\log n$ 的下极限至少为 $1/\log4$。这些长度 $n$ 有对数密度一、自然上密度一。前者按每壳有界调和质量求和。后者因好编号含任意长的连续串。没有推出自然下密度一。[全部长度的定性定理](prefix-superlinear-order.md)仍有独立意义。

## 为什么只需要一个齐次层

若 (2) 失败，置 $v=q/\gcd(q,a10^h-b)<T^{\sigma/L}$。用 [Ridout 的乘积不等式](doubled-prefix-rational-orbit.md)于 $D/T$，有
\[
 [D]_{\{2,5\}}\ll_{\alpha,\tau} T^\tau(1+|c|).
\]
确实对 $g=(D,T)$ 约分后，两个平滑部分分别为 $[D]_{\{2,5\}}/g,T/g$，代回并用 $g^{-\tau}\le1$ 即得。取 $\tau=.005$，最终平滑部分小于 $T^{.01}$。因 $q\mid v(a10^h-b)$ 且右端非零，必有 $h>.95n$。

在 $\lambda=1/4,3/4$ 中选一个，置 $e=\lfloor\lambda n\rfloor$，使 $s=(e-h)\bmod n$ 落在 $[n/5,4n/5]$。两备选在长度 $n$ 的圆上相隔 $\lfloor n/2\rfloor$ 或 $\lceil n/2\rceil$，故可选。写
\[
 h+s=(d+1)n+e,\quad 0\le d\le k,\qquad
 z=\frac{v10^s(a10^h-b)}D\in\mathbb Z,\qquad A=va .
\]
整数性由 $10^s$ 吸收平滑部分。令 $H_d(X)=\sum_{j=0}^d(\alpha-X)^j/\alpha^{j+1}$。精确余项为 $(1-X/\alpha)^{d+1}/X$。于是
\[
 |z-A10^e T^d H_d(D/T)|\le T^{-.15}.                                      \tag{3}
\]
低项至多 $O_\alpha(T^{-.2+2\sigma/L})$。高项余量至多
$O_\alpha(1)^{d+2}T^{\lambda-1+2\sigma/L+(d+1)\sigma/L^2}$。
关于 $H_d$ 的关键是只剩一层齐次坐标，无需同时为每个次数各补一组。

## 定量子空间定理的权

引用 [Evertse–Ferretti，Annals 2013，定理 2.3、(2.22)–(2.25) 与命题 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf)。以下对固定 $d,\lambda$ 只用一组形式和权，甚至不依赖上限 $k$。置 $M=d+2$，坐标为
\[
 x_j=A10^e T^{d-j}D^j\quad(0\le j\le d),\qquad z.
\]
实处三角变换为 $A10^e T^{d-j}(T\alpha-D)^j$，最后形式为 (3) 左端的有符号差。行列式为 $\pm1$。取包含 $\alpha$ 的固定正规闭包。每个无穷处选逆嵌入下的系数，使有理输入的普通模长相同，再按局部次数占比归一。有限处取原坐标。于是行列式积为一，形式总数 $R=O_\alpha(M)$，各形式对数高度 $O_\alpha(M\log(2M))$，由行列式界 $\log H_{\mathcal L}\ll_\alpha M^{O(1)}$。

以 $T$ 为底，未归一的实处上界指数依次取
\[
 d-j+\lambda+.005/M,\qquad -.15.
\]
对 $p=2,5$ 取 $-(d-j+\lambda)\log_{10}p + .005/M$，末坐标取 0。向下取整的误差至多一位，常数项也由余量吸收，因为 $M\le L$ 且 $n$ 远大于 $M^2$。各处均按局部次数占比分摊。其他地方取零。记这些指数为 $b_{iv}$，总和小于 $-.12$。每处减去行均值 $\bar b_v$，再除以 $10M$ 得 $c_{iv}$，有 $\sum_v\max_i c_{iv}\le1$。取
\[
 Q=T^{10M},\qquad \delta=1/(100M^2).
\]
扭曲高度至多 $T^{\sum_v\bar b_v}\le Q^{-\delta}$。由原文，除一个固定真子空间外，足够大的 $Q$ 必落在
$O_\alpha(4^M M^{14}\log(2M))$ 个区间 $[Q_i,Q_i^\omega)$，$\omega\ll_\alpha M^2\log(2M)$。每个区间只涉及 $O_\alpha(\log(2M))$ 个二进编号。原文的小高度门槛为 $\max(H_{\mathcal L}^{1/R},M^{1/\delta})$，此处已超过。

## 固定例外空间也能排除

命题 17.5 及例外空间的高度界给其对数高度 $\ll_\alpha4^M M^{O(1)}$。归一一个非零 Plücker 坐标，用 Cramer 法取一条非零关系。空间在固定数域上定义，按有理基拆开再取一条非零有理关系即可。所得整系数对数高度 $B\ll_\alpha4^M M^{O(1)}$。若关系含 $z$，将 (3) 代回。除去 $A10^e T^d$，得到
\[
 |F(D/T)|\le \exp(O(B))T^{-d-\lambda-.15},\qquad
 F(X)=R_0(X)+b_0 H_d(X),
\]
其中 $R_0$ 为次数至多 $d$ 的整多项式，$b_0$ 为整数，不同时为零。$H_d(0)=(d+1)/\alpha$ 无理，故 $F$ 不恒零。

令 $r$ 为 $F$ 在 $\alpha$ 的根重数，非根取零。若 $b_0=0$，则 $2r\le d$。否则
\[
 XF(X)=XR_0(X)+b_0-b_0(1-X/\alpha)^{d+1},
\]
所以非零有理多项式 $XR_0+b_0$ 在 $\alpha$ 处至少有 $r$ 重根，$2r\le d+1$。这一步避免了对 $|\{T\alpha\}|$ 取随 $d$ 缩小的指数门槛。

令 $B'=O_\alpha(B+M^{O(1)})$。在 $\alpha$ 展开的各系数有上界 $\exp(B')$，非零者有下界 $\exp(-B')$，由固定域上的范数即可。Ridout 给 $|D-T\alpha|\ge\|T\alpha\|\ge T^{-.01}$。又 $|D/T-\alpha|\le 2T^{-1+\sigma/L^2}$。当 $n\gg_\alpha B'+1$，首个非零项支配，故
\[
 |F(D/T)|\ge\tfrac12\exp(-B')T^{-1.01r}.
\]
这与上界矛盾，因为 $r\le\min(d,(d+1)/2)$。一切门槛在下述分层中一致满足，Ridout 的固定起点不要求有效。

## 例外尺度总账

固定上限 $K$，对 $d\le K$ 和两种 $\lambda$ 求和，几何级数给例外编号至多
\[
 O_\alpha(4^K(K+3)^{14}\log^2(K+3)) .                                   \tag{4}
\]
此处仅计超过前述高度门槛的编号。令 $U\le m<2U$，取该段 $k(m)$ 的最大值为 $K$。所有对数高度门槛至多 $4^{O_\alpha(K)}$ 加固定常数，而 $n\ge2^U$。权只依赖 $d,\lambda$，故不必再逐个 $k$ 计费。(4) 除以 $U$ 至多常数乘 $(\log\log U)^2/(\log U)^\varepsilon$，趋零。对二进的 $U$ 求和即得密度结论。

本证明使用已有的定量子空间定理。尚未核定这一具体应用的文献优先权。长乘法阶允许周期内缺少指定数字，因而单凭 (1) 仍不能断言原数有无穷多个 7。

## 有效计数与更短的周期词

上面两次使用定性 Ridout 均可替换，因而 (4) 可有效控制**坏编号的个数**，不提供最后一次出现的有效位置。以下给出细节，也用于精度可变的倒数估计。

* 若平滑部分超过 $T^{.01}$，则某个 $p=2,5$ 处有 $|D|_p<T^{-.005}$。对 $(T,D)$，实处用 $T,D-\alpha T$，指数取 $1,.001$。两有限素数处 $T$ 的指数各取 $-\log_{10}p$，$D$ 在该素数处取 $-.005$，另一处取零。总和小于零。按上文归一，维数二、两种权。固定例外直线给固定有理斜率，与 $\alpha$ 的距离有有效正下界。余下坏编号总数有有效常数界。
* 给 $0<u\le.01$，若 $\|T\alpha\|<T^{-u}$，改用最近整数作第二坐标，实处第二指数取 $-u$，有限处第二指数取零。取 $Q=T^{10},\delta=u/25$。每个固定 $u$ 下至多 $O_\alpha(u^{-2}\log^2(2/u))$ 个坏编号，包括小参数。固定例外直线的高度在此与 $u$ 无关，仍由命题 17.5 有效控制。上文只需 $u=.01$。

以下是对[倒数圆距离](reciprocal-word-transition.md)可随尺度增长的版本。固定 $0\le\gamma<1/3$ 与 $b>0$，满足
\[
                     3\gamma+b\log4<1 .
\]
置 $\eta=m^{-\gamma}/4,\ k=\lfloor b\log m\rfloor,\ L=k+3,\ J=\lceil20/\eta\rceil$。在密度一的编号上，对全部对应 $n$ 同时有
\[
 \boxed{\ \|a10^h/D\|\ge T^{-\eta}\quad
 (n\le h\le kn,\quad 1\le |a|\le T^{\sigma/(JL)},
       \quad |c|\le T^{\sigma/(JL^2)}) .\ }                              \tag{5}
\]
因而从 $1/D$ 跳过 $h$ 位后，开头 $p+\lceil\eta n\rceil+1$ 位不可能是周期 $p\le\sigma n/(JL)$ 的词。事实上取 $a=10^p-1$，与无限周期延拓比较给圆距至多 $10^{-\lceil\eta n\rceil-1}$。该推论也排除同样长度的纯 0 或纯 9。

证明在 $U\le m<2U$ 取最大次数 $K$ 和最大分母 $J_*$。为避免逐 $J$ 收费，用统一网格分母 $J_*=:J_0$。各 $J$ 相差不到两倍。若 (5) 失败，将最近整数乘 $10^s$ 得 $z$，取 $0\le s\le3n/J_0$，使 $h+s=(d+1)n+e$，其中 $e=\lfloor\lambda n\rfloor,\ \lambda=j/J_0,\ 1\le j<J_0$。圆上相邻网格间隔至多 $2n/J_0+1$，故可取。此时 $0\le d\le K$。取 $A=a$。放大后的近整误差至多 $T^{-17/J_0}$。Taylor 误差至多
$O_\alpha(1)^{d+2}T^{-1/J_0+2\sigma/(J_0 L)+2(d+1)\sigma/(J_0L^2)}$，
于是 (3) 可取右端 $T^{-.8/J_0}$。

上文实处末权换为 $-.8/J_0$，其余所有 $.005/M$ 缓冲换为 $.005/(J_0 M)$，取 $\delta=1/(100J_0 M^2)$，$Q$ 不变。对例外关系，在剔除 $u=1/(8J_0)$ 的二维坏编号后，首项下界中的 $1.01r$ 改为 $(1+u)r$，上界中的 $.15$ 改为 $.8/J_0$。因 $r\le\min(d,(d+1)/2)$，仍有至少 $1/J_0$ 的指数余量。所有小参数和高度门槛在 $n\ge2^U$ 时均被吸收。按网格、次数和区间求和，坏编号数至多
\[
 O_\alpha(4^K(K+3)^{14}J_0^3\log^2(2(K+3)J_0))
       = U^{b\log4+3\gamma+o(1)} .
\]
其中 $J_0^3$ 的两次来自定理的 $\delta^{-2}$，一次来自网格。分层求和即得。若只要求固定 $\eta\in(0,1/4]$，同证也可用 (1) 的临界 $k$。

[可变次数的真实尾部小值界](variable-degree-tail-windows.md)处理更一般的多项式和多个截点，所需维数不同。这里的提速来自只保留一个齐次层。

## 有限复算

[整数脚本](typical_prefix_order.py)取 $\sqrt2$，$n=20,40,80$，同时检查 $-2\le c\le2$、$1\le h\le10n$。十五个去掉 2、5 的模数均未在此范围回到 1。再取 $1\le a\le9,\ 1\le |b|\le9$，三种长度下 (2) 左端遍历所得最大值依次为 60803、50289、145241。脚本还逐项核对四分点平移、适用时的整除以及小倍数的最近圆距离。这里的 $10n$ 是另选的有限试算范围，不能由渐近定理代入这些小样本得到。

[Lean](Formal/DecimalBlocks/TypicalPrefixOrder.lean)核验两四分点的整数取整、平滑部分和余因子的整除拼接、变网格时的根重数预算。Taylor 精确余项已在[倒数模块](Formal/DecimalBlocks/ReciprocalTransition.lean)检验。定量子空间定理及本篇整体仍为书面证明。
