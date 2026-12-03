# 两个分别截断的整值二次多项式像，有多少个不同和值？

令 $P,Q$ 为次数恰为二的整值多项式，即在所有整数上取整数值。任取两个长度至多为 $N$ 的实区间 $I,J$，设
$$
 A=P(\mathbb Z)\cap I,\qquad B=Q(\mathbb Z)\cap J,\qquad
 \delta=1-\frac{1+\log\log2}{\log2}=0.08607\ldots .
$$
对所有 $N\ge16$，有绝对常数 $C$ 使
$$
 |A+B|\le \frac{CN}{(\log N)^{\delta/3}(\log\log N)^{1/2}}.       \tag{1}
$$
对数为自然对数。多项式、两首项的符号、输入平移、两个值域区间均可随 $N$ 任意改变；进一步限制两个整数输入的范围也适用。这里计不同和值，每一项先在各自的长度 $N$ 区间中截断。

## 输入个数与斜率

整值二次式具有 $a\binom{x}{2}+b x+c$ 的形式，其中 $a,b,c$ 是整数，由 $0,1,2$ 处的有限差分即得。故加倍两个多项式和值域区间，只把长度上界换为 $2N$，和值个数完全相同。下文证明整系数情形。记
$$
 P(x)=ax^2+cx+e,\qquad Q(y)=by^2+fy+g,\qquad ab\ne0.
$$
设 $U=\#\{x\in\mathbb Z:P(x)\in I\}$，$V$ 为另一边的输入数。若 $U\ge4$，在顶点同一侧可取至少 $\lceil U/2\rceil$ 个输入，离顶点最近与最远的两个相距 $D\gg U$。这两个点的函数值差的绝对值为 $D$ 乘两端斜率绝对值的平均，且至少为 $|a|D^2$。由区间长度至多为 $N$ 可知 $|a|\ll N/U^2$，最远选点 $x_1$ 的斜率绝对值至多 $2N/D$。对任意入选的 $x$（包括顶点另一边），
$$
 P'(x)^2-P'(x_1)^2=4a(P(x)-P(x_1))
$$
给出 $|P'(x)|\ll N/U$。于是无论顶点或区间平移多远，都有 $U\ll1+\sqrt{N/|a|}\ll\sqrt N$。对 $Q,V$ 同理。

取 $T=(\log N)^{\delta/3}(\log\log N)^{1/2}$。若 $UV\le N/T$，用输入对数即得 (1)。以下可取 $N$ 充分大并设 $UV>N/T$，有限个较小长度由扩大绝对常数覆盖。两边均有 $U,V\gg\sqrt N/T>4$。写 $u=U/\sqrt N$、$v=V/\sqrt N$，则 $uv>1/T$，且
$$
 |a|\ll u^{-2},\quad |b|\ll v^{-2},\quad
 |X|=|2ax+c|\ll\sqrt N/u,\quad |Y|=|2by+f|\ll\sqrt N/v.       \tag{2}
$$

## 分裂时归到乘法表

对 $m=P(x)+Q(y)$ 有
$$
 W(m)=4abm+C_0=bX^2+aY^2,\qquad
 C_0=bc^2+af^2-4ab(e+g).                                         \tag{3}
$$
若 $-ab$ 为完全平方数，则 $a,b$ 异号且 $|a|=d r^2,\ |b|=d s^2$，其中 $d$ 为同一个正的无平方因子整数。此时 $W(m)$ 为 $\pm d(sX+rY)(sX-rY)$。由 (2)，两个整数因子的绝对值均至多 $C_1\sqrt N/(uv)\le C_1 T\sqrt N$。映射 $m\mapsto W(m)$ 单射。去掉符号与零，这些乘积位于边长 $M=\lceil C_1T\sqrt N\rceil$ 的乘法表内。

Ford 证明，$M$ 阶乘法表中不同正整数的个数为 $\asymp M^2/((\log M)^\delta(\log\log M)^{3/2})$。代入上述 $M$，得到的上界为 $O(NT^2/((\log N)^\delta(\log\log N)^{3/2}))=O(N/T)$。这一估计同时处理了远离二次曲线顶点的输入。[Ford，Annals of Mathematics 168 (2008)，第 373 页，推论 3](https://annals.math.princeton.edu/wp-content/uploads/annals-v168-n2-p01.pdf#page=7)

## 非分裂时的统一局部筛

现在 $-ab$ 非平方。由 (2)，$|ab|\ll T^2$。下面在任意长度至多 $2N$ 的区间中，对 (3) 的所有可表示整数 $m$ 给出 $N(\log N)^{-1/2+o(1)}$ 的统一上界。整个论证允许 $C_0$ 任意大。

令 $\chi$ 为二次数域 $\mathbb Q(\sqrt{-ab})$ 对应的本原实 Dirichlet 特征。具体可取该域基本判别式的 Kronecker 符号，其模数 $D\le4|ab|$；在奇素数 $p\nmid 2ab$ 上等于 Legendre 符号 $(-ab/p)$。这是非主特征。若 $\chi(p)=-1$，模 $p$ 的方程 $bX^2+aY^2=0$ 只有 $(0,0)$ 一解。因此 $p\mid W(m)$ 必推出 $p^2\mid W(m)$。$4ab$ 在模 $p^2$ 下可逆，所以 $p\parallel W(m)$ 恰排除 $p-1$ 个模 $p^2$ 的 $m$ 剩余类，其比例为 $\lambda_p=(p-1)/p^2$。

**可用素数的总权重。** 对 $z\ge3$ 有
$$
 \sum_{\substack{p\le z,\ p\nmid2ab\\ \chi(p)=-1}}\lambda_p
 \ \ge\ \tfrac12\log\log z-O\big(1+\log\log(3|ab|)\big).        \tag{4}
$$
为核实一致性，取 $\sigma=1+1/\log z$。Chebyshev 的 $\pi(t)\ll t/\log t$ 与分部求和给
$$
 \sum_{p\le z}(p^{-1}-p^{-\sigma})\ll
 \frac1{\log z}\sum_{p\le z}\frac{\log p}{p}\ll1,\qquad
 \sum_{p>z}p^{-\sigma}\ll1 .
$$
第二式的积分令 $s=\log t/\log z$ 后由 $\int_1^\infty e^{-s}ds/s$ 控制。故从 Euler 乘积取对数（全部素数幂次至少二的项之和有界），得 $\sum_{p\le z}1/p=\log\zeta(\sigma)+O(1)=\log\log z+O(1)$，及 $\sum_{p\le z}\chi(p)/p=\log L(\sigma,\chi)+O(1)$。非主特征在整周期上的和为零，故部分和绝对值至多 $D$。在 $D$ 处分开 Dirichlet 级数并分部求和，得 $0<L(\sigma,\chi)\ll\log(3D)$。将这两条素数和相减并除以二，去掉 $p\mid2ab$，代价至多 $O(1+\log\log(3|ab|))$。最后以 $1/p-1/p^2$ 替换 $1/p$ 只再损失常数，得到 (4)。

**截断容斥的余项。** 取偶数 $k=2\lceil5\log\log N\rceil$，$z=N^{1/(20k)}$，只用 (4) 中至 $z$ 为止的素数。记 $S=\sum\lambda_p\le\log\log N+O(1)$。若 $j\le k$ 个不同素数的乘积为 $d$，中国剩余定理给出其坏事件交集恰占 $\prod_{p\mid d}(p-1)$ 个模 $d^2$ 的类。在由 $L\le 2N+1$ 个连续整数组成的区间中，交集数与 $L\prod_{p\mid d}\lambda_p$ 之差绝对值至多 $\prod_{p\mid d}(p-1)$。求和至 $k$ 阶，全部格点取整误差至多 $O(k z^{2k})=O(kN^{1/10})$，因为第 $j$ 阶的子集数至多 $z^j$，每项误差至多 $z^j$。

偶数阶 Bonferroni 截断给出筛后整数数目的上界。其主项同独立概率的完整乘积相比，超额至多为第 $k+1$ 阶对称和，故总数至多
$$
 L\left(\prod_p(1-\lambda_p)+\frac{S^{k+1}}{(k+1)!}\right)+O(kN^{1/10}).
$$
阶乘界给第二项括号内的余量 $\le(eS/(k+1))^{k+1}\ll(\log N)^{-10}$。由 (4)、$\log z=\log N/(20k)$ 及 $|ab|\ll T^2$，完整乘积 $\le e^{-S}\ll (\log N)^{-1/2}(\log\log N)^{O(1)}$，其中隐常数均为绝对常数。这证明了所述非分裂上界，比 (1) 所需的 $N/T$ 小。

## 数量级与截断条件

在允许的例子中，取 $P(x)=N-x^2$、$Q(y)=y^2$，两边只保留 $[0,N]$ 内的值，其中 $N$ 为整数。对 $1\le u,v\le M=\lfloor\sqrt N/2\rfloor$，取 $x=u+v$、$y=u-v$，得到和值 $N-4uv\in[0,N]$。由同一乘法表定理，这一族至少给出常数乘 $N/((\log N)^\delta(\log\log N)^{3/2})$ 个不同和值。因此 (1) 的对数指数与这个下界之间仍有差距。

若只在相加后才截断，则 $x^2-y^2$ 已能表示所有奇数和 4 的倍数，在 $[1,N]$ 中有 $3N/4+O(1)$ 个不同值。若容许一个多项式为一次，$P(x)=x$ 单独就能填满截断区间，再取 $Q(0)=0$ 仍有同一障碍。
