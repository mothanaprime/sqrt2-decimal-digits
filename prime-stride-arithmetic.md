# 一个素数公步长中的分子剩余类与 Pell 范数

令 $N=10^k$、$k\ge2$、$H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$、$\mathcal P=\{q\text{ 素数}:H/(2r)<q\le H/r\}$。对 $1\le t<r$，写 $d=qt$、$G=10^q-1$。在 $0\le i<N-d$ 观察命中 $|10^i(10^d-1)x-p|<1/N$。游程长度 $m$ 按连续命中的起点数计。若游程中的有理相位 $p/(10^d-1)\bmod1$ 的最小十进制周期为 $d$，称游程为原始。沿游程，最近整数依次乘 10，故最小周期不变。游程起点若 $i>0$，必有 $10\nmid p$。[游程和最小周期](short-lag-quadratic.md)

## 公因子怎样限制浅层命中的分子

固定 $q,t$，在每个游程起点记录
$$
  c_i=10^{-i}p\pmod G .
$$
$10$ 在模 $G$ 下可逆。若起点 $i<j=i+h$ 颜色相同，$G\mid p_j-10^h p_i$。而
$$
  |p_j-10^h p_i|<(10^h+1)/N\le G\qquad (h\le q+k-1).
$$
从而 $p_j=10^h p_i$，与 $10\nmid p_j$ 矛盾。因此**固定颜色的游程起点至少相距 $q+k$**，包括 $i=0$ 与下一个起点之间。任取 $B$ 个颜色，来自这些颜色且长度 $m\le W$ 的命中，每个 $d=qt$ 至多有
$$
 B W\left(1+\frac{N}{q+k}\right).                                      \tag{1}
$$
$W$ 可以随尺度变化。这对任意实数 $x$ 成立，原始游程也在计数范围内。

一个由算术决定的颜色集合可以在每个 $q$ 上明确写出。令 $F_q=(10^q-1)/9$。对素数 $q>5$，$F_q\equiv q\pmod3$，从而 $\gcd(F_q,9)=1$；又由 Fermat 小定理 $q\nmid F_q$。每个素因子 $p_0\mid F_q$ 上 10 的乘法阶恰为 $q$，因为 $p_0\nmid 9$。于是 $p_0\equiv1\pmod {2q}$。只要
$$
         G/\gcd(G,p)<2q+1 ,
$$
该商就只能是 9 的因子。等价地，在此条件下 $F_q\mid p$，而 $F_q\mid p$ 也必给出此条件。这恰好选出模 $G$ 的九个颜色 $0,F_q,\ldots,8F_q$。对 $W\ll k$，由 (1) 得到**每一个候选素数**上，这些短游程（包括其中所有短原始游程）的组内平均都是 $O(N^{3/5}k)$。若 $F_q\nmid p$，则既约分母至少保留 $G$ 中一个 $\ge2q+1$ 的素因子。只知这个素因子存在还不能控制其余分子的出现次数。

## 迟起点在每个 Pell 单位轨道中只能出现两次

以下专取 $x=\sqrt2$。将游程中的完整分数约去公因子
$$
   \frac p{10^i(10^d-1)}=\frac ab,\qquad (a,b)=1,\quad b>0,\qquad D=|a^2-2b^2| .
$$
同一游程上 $a/b$ 和 $D$ 都不变。将正实数 $a+b\sqrt2$ 按乘以 $U=3+2\sqrt2$ 的整数次幂归为轨道。取 $J=2+\lceil\log_2(2N+2)\rceil$。**同一条单位轨道上，所有 $1\le d<H$ 合计，起点 $i\ge J$ 的原始游程至多两条。**

证明。每个这样的起点可选 $\ell\in\{2,5\}$ 使 $\ell\nmid p$，故 $\ell^i\mid b$，并有 $\ell\nmid D$。若同轨的两个点选到相同的 $\ell$，记 $(a'+b'\sqrt2)/(a+b\sqrt2)=U^n=A_n+B_n\sqrt2$。共有
$$
     a b'-b a'=(a^2-2b^2)B_n .
$$
所以 $\ell^{\min(i,j)}\mid B_n$。对于 $n\ne0$ 有
$$
 v_2(B_n)=1+v_2(n),\qquad
 v_5(B_n)=\begin{cases}0&3\nmid n,\\1+v_5(n)&3\mid n.\end{cases}        \tag{2}
$$
因此 $|n|\ge 2^{\min(i,j)-1}$。另一方面，对所有这些点，
$1<a+b\sqrt2<4\cdot10^N$（$i+d<N$）。由于 $U^2>10$ 且 $U^2>4$，$|n|<2N+2$，矛盾。

若 $n=0$，两个既约分数相同。异时刻 $i<j$ 给同一分数将迫使 $10\mid p_j$，因为 $10^d-1$ 与 10 互素。同一时刻同一分数给出相同的有理相位，原始性保证滞后等于其唯一最小周期。因此两条游程相同。两个素数 $\ell$ 所容许的两条给出所述上界。

式 (2) 有直接证明。若 $z=A+B\sqrt2$，$\ell\mid B$、$\ell\nmid A$，则 $(z^u)$ 的根号系数除以 $B$ 后，模 $\ell$ 恰等于 $uA^{u-1}$。$\ell\nmid u$ 时其估值和 $B$ 的相等。当 $\ell=2$，平方的根号系数是 $2AB$；当 $\ell=5$，五次方的是 $5A^4B+20A^2B^3+4B^5$，恰比 $B$ 多一因子 5。用 $B_1=2$、$U^3=99+70\sqrt2$，得到所有 $n>0$ 的公式，$3\nmid n$ 时用 $U^3\equiv-1\pmod5$。负指数改变 $B_n$ 的符号。这也是 Lucas 序列估值的一例。[Sanna 的一般估值定理](https://www.fq.math.ca/Papers1/54-2/Sanna02242016.pdf)

## 可避开指定的大范数，包括接近分母大小的范数

给定任意有限的正整数集合 $\mathcal D$，允许逐尺度改变。令 $M(\mathcal D)$ 表示这些绝对范数所容许的**原始整数点的单位轨道数**，其中原始整数点指 $(a,b)=1$，取 $a+b\sqrt2>0$。有有效的界
$$
 M(\mathcal D)\le 2\sum_{D\in\mathcal D}2^{\omega(D)},\qquad
 M([1,Y])\ll Y.                                                         \tag{3}
$$
对于第一个界，固定范数符号和 $D$。因 $\gcd(b,D)=1$，可取 $s=a/b\bmod D$，它满足 $s^2\equiv2\pmod D$。两个点若有同一根，其商
$$
 \frac{c+d\sqrt2}{a+b\sqrt2}=
 \frac{ac-2bd+(ad-bc)\sqrt2}{a^2-2b^2}
$$
的两个系数皆为整数，且范数为 1。每个正的整数系数范数 1 单位都是 $U$ 的整数次幂。事实上，乘以 $U$ 的适当整数幂可令其嵌入落在 $[1,U)$ 内，此区间内的根号系数 $(z-1/z)/(2\sqrt2)$ 位于 $[0,2)$。值 1 不可能，因为实部的平方将等于 3，余下的单位只能是 1。奇素数幂模数上 $s^2=2$ 至多两根（模素数的根非零且导数可逆），若 $2\mid D$ 则 $a$ 偶、$b$ 奇，因此 $2\parallel D$。由中国剩余定理得第一界。模 1 取唯一剩余类。

证明第二界时，将每个轨道选一个代表 $z$ 使 $\sqrt D\le z<U\sqrt D$。共轭的绝对值不超过 $\sqrt D$，故两个整数坐标皆为 $O(\sqrt Y)$，这种格点总数为 $O(Y)$。

对任意 $\mathcal D$ 和任一长度上限 $m\le W$，取 $A_d^*(\mathcal D,W)$ 为同时满足范数、原始性和游程长度三条件的命中数。晚起点产生的游程总数不超过 $2M(\mathcal D)$。早起点的命中对每个滞后只占前 $J+W$ 个时刻。各候选素数的滞后组两两不交，故
$$
 \frac1{|\mathcal P|}\sum_{q\in\mathcal P}\frac1r\sum_{t<r,\ t\ge1}A_{qt}^*(\mathcal D,W)
 \ \ll\ k+W+\frac{W\log N}{H}M(\mathcal D).                            \tag{4}
$$
隐含常数绝对。若固定任意一个候选 $q$，其组内平均也有 $J+W+2WM(\mathcal D)/r$ 的上界。

特别地，若 $M(\mathcal D)=o(H/(r\log N))$，则除 $o(|\mathcal P|)$ 个素数外，组内在 $i\ge J$ **完全没有**这些范数的原始游程起点，长度无需限制。对单个任意大的奇素数范数，(3) 已给出最多四条单位轨道，即最多八个迟起点，即便范数远大于 $\exp(H)$ 也成立。对区间 $[1,Y]$，取 $W=6k$、$Y\le N^{3/2-\sigma}$、固定 $0<\sigma<1$，式 (4) 是 $O(N^{1-\sigma}\log^2 N+k)$。该区间也可由针对 $\sqrt2$ 的丢番图逼近获得更强的定位；这里的单位轨道证明完全有效，并允许 $\mathcal D$ 包含任意大的稀疏范数。

## 用两个 $p$ 进对数定位每一条小范数游程

对于**每一条**游程的起点，不用原始性，令 $L=\log(2D)$（自然对数）。有绝对、有效的常数，使
$$
             i\ll L\big[1+\log(2+d/L)\big].                              \tag{5}
$$
特别地，给定固定 $B>0$，在 $D\le N^B$、$m\le W$ 时，这些段里的全部命中都位于前 $O_B(k^2+W)$ 个时刻，对每个滞后、每个素数成立。对于 $D\le\exp(CH)$ 的更大区间，任意游程的起点均为 $O_C(H)$。原有范数界 $m<i+d+1$ 又将整条游程都定位在前 $O_C(H)$ 个时刻。

证明只需考虑 $i>0$。仍选 $\ell\in\{2,5\}$ 使 $\ell^i\mid b$、$\ell\nmid D$。写 $\alpha=a+b\sqrt2=\gamma U^n$，取 $\sqrt D\le\gamma<U\sqrt D$。因 $\sqrt D\le\alpha<4\cdot 10^{i+d}$，有 $0\le n\ll 1+i+d$。$\gamma,\bar\gamma$ 都是代数整数，两个实嵌入的绝对值均不超过 $U\sqrt D$，故绝对对数 Weil 高度 $h(\gamma/\bar\gamma)\ll L$。另有
$$
 \Xi=U^{2n}(\gamma/\bar\gamma)-1=\alpha/\bar\alpha-1=2b\sqrt2/\bar\alpha\ne0 .
$$
取 $\ell$ 上方素理想 $\mathfrak p$。$\bar\alpha,\gamma,\bar\gamma$ 在此处都是单位，因为它们是代数整数且各自的二次范数不被 $\ell$ 整除。因此 $\operatorname{ord}_{\mathfrak p}\Xi\ge i$。可以固定取域 $\mathbb Q(\sqrt2,\zeta_3)$（$\ell=2$）或 $\mathbb Q(\sqrt2,\sqrt{-1})$（$\ell=5$），以满足 Yu 原文条件 (1.2)。两种域及其上方素理想都只有有限种选择。

Yu 的定理 1 已给 $i\ll L\log(2N)$。定理 2 还能去掉式中对整个观察长度的依赖。取 $\alpha_1=U$、$b_1=2n$、$\alpha_2=\gamma/\bar\gamma$、$b_2=1$，所以 $\operatorname{ord}_{\ell} b_2=0$ 满足其条件 (1.13)。在原文记号中取 $B_2=1$、$B_0=\max(3,2n)$ 作为指数上界 $B$；第一因子的修正高度为固定常数，第二因子的修正高度为 $O(L)$。在定理 2 中令 $\delta=c\min(1,L/B_0)$，$c>0$ 取为满足 (1.14) 后所述限制的有效固定常数。则 $\delta B_0/B_2\ll L$，而 $\widetilde h\ll 1+\log(2+B_0/L)$。由此 $i\ll L\log(2+(i+d)/L)$。置 $y=i/L$、$z=d/L$，使用 $2+y+z\le(2+z)(1+y)$ 以及 $\log(1+y)\le y/(2C)+O_C(1)$ 吸收右侧的 $y$，即得 (5)。[Kunrui Yu，*p-adic logarithmic forms and group varieties II*，定理 1 和定理 2](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf#page=2)

该证明使用 $\sqrt2$ 所在域的单位群和两个固定的有限素数。有效常数由 Yu 的显示式提供。极大的计算常数使 (5) 更适合用来区分随尺度增长的量级。若范数与分母本身一样大，高度项 $L$ 仍可能与 $i$ 同阶。

## 范数可以极大，只要它的素因子受控

记 $s=\omega(D)$、$\log$ 为自然对数。每个游程起点还满足一个**不含各个素因子重数**的有效估计
$$
 i\le \exp\!\big((s+2)\log(s+2)+O(s+1)\big)\,
          \log(2N)\prod_{p\mid D}\log(2p).                               \tag{6}
$$
隐含常数绝对。如果 $p\le N^B$ 对每个 $p\mid D$ 成立，$B>0$ 固定，则有以下推论。

* $s$ 固定时，$i\ll_{s,B} k^{s+1}$。这些范数可以是任意大的素数幂，也允许各个滞后和起点采用不同的素数；限制施加在素因子上。
* 若 $s\le c\log N/\log\log N$，$c>0$ 固定，则 $i\le N^{2c+o(1)}$。例如 $c=1/8$ 时，对每一个 $d<H$，这些游程中的**所有**命中都在前 $O(H)$ 个时刻。若只取 $m\le 6k$，则每个滞后只占 $N^{1/4+o(1)}$ 个时刻。
* 若进一步把全部素因子限制为 $p\le o(\log N)$，则可去掉对 $s$ 的事先假设，仍有 $i\le N^{o(1)}$。这是因为素数定理给 $s=o(\log N/\log\log N)$，从而 (6) 右侧的对数是 $o(\log N)$。该推论也由初等的 Chebyshev 素数上界得到。

证明。$\mathbb Z[\sqrt2]$ 对绝对范数是 Euclidean 整环：将商的两个有理坐标分别舍入，误差坐标 $u,v$ 满足 $|u|,|v|\le1/2$，则 $|u^2-2v^2|\le1/2$。奇素数 $p\mid D$ 时，上文得到 $2$ 是模 $p$ 的非零平方，故 $p$ 在该环分裂为两个共轭素理想。这两者不能同时整除 $\alpha$，否则 $p$ 整除 $\alpha=a+b\sqrt2$，与 $(a,b)=1$ 矛盾。选其中实际出现的素理想的生成元 $\pi_p$，它的绝对范数为 $p$。选定符号及 $U$ 的乘幂，使 $\sqrt p\le\pi_p<U\sqrt p$，故 $h(\pi_p/\bar\pi_p)\ll\log(2p)$。

令 $\epsilon$ 为剩余单位，$e_p=v_p(D)$，$\alpha$ 的分解为 $\epsilon$ 乘上 $\prod_{p\mid D,\ p\text{ 奇}}\pi_p^{e_p}$ 以及可能的 $\sqrt2$ 因子。所有单位都是 $\pm(1+\sqrt2)^v$：正范数的情形由上面证明的 $U$ 分类给出，范数 $-1$ 的情形先除以 $1+\sqrt2$。将共轭比平方以一并消去符号和 $\sqrt2$ 的贡献，得到
$$
 \left(\frac{\alpha}{\bar\alpha}\right)^2
 =U^{2v}\prod_{p\mid D,\ p\text{ 奇}}
          \left(\frac{\pi_p}{\bar\pi_p}\right)^{2e_p}.
$$
$D\ll10^{i+d}$，所以 $e_p\ll N$；又 $\sum e_p\log\pi_p\ll\log(2D)$，结合 $\alpha<4\cdot10^{i+d}$ 得 $|v|\ll N$。左侧减 1 等于 $4ab\sqrt2/\bar\alpha^2$，非零，在所选 $\ell$ 上方理想的估值至少是 $i$。所有参与的因子都是此处的单位，因为 $\ell\nmid D$。

用 Yu 原文首页 (1.1)–(1.2) 之间的显式估计，固定已选数域、底层素数 $\ell\in\{2,5\}$，对 $n$ 个因子的常数至多为 $\exp((n+1)\log(n+1)+O(n+1))$。取 $n=1+\omega_{\rm odd}(D)$，代入上述指数和高度即得 (6)。对于第二条推论，$s\log(s+2)$ 以及 $\sum_{p\mid D}\log\log(2p)$ 各至多为 $(c+o(1))\log N$。从起点到任意命中时刻至多再走 $m-1<i+d$ 步，因此这个起点上界也能定位整条游程。[Yu，首页的显式上界和定理 1](https://matwbn.icm.edu.pl/ksiazki/aa/aa89/aa8944.pdf#page=1)

该估计仍留下一种可能：在很多时刻分别产生不同且很大的范数。任何单个 Pell 单位轨道都无需重复，就足以使组内总命中数超出目标。式 (1) 也允许这些起点采用不同的公因子剩余类。现有两种分组尚未给这个剩余部分的总量上界。

Lean 检验了同根给出整数范数 1 的商、Pell 行列式、二与五的估值递推及种子、非三倍指数模五的排除，同色规范起点的分离、以及从对数不等式吸收未知下标的实数步骤。Yu 的外部定理及代数高度估计、根数的中国剩余估计、单位轨道数及最后的计数求和采用上面的书面证明。[PrimeStrideArithmetic.lean](Formal/DecimalBlocks/PrimeStrideArithmetic.lean)
