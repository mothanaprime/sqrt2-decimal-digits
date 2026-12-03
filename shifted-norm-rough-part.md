# 每个小数截断范数中的大素因子

取 $A_n=\lfloor10^n\sqrt2\rfloor$ 和 $F_n=(9A_n+7)^2-2(9\cdot10^n)^2$。写 $P^+(|F_n|)$ 为其最大素因子，约定 $P^+(1)=1$，并用自然对数定义
$$
 L_n=\frac{\log n\,\log\log n}{\log\log\log n},\qquad
 R_n(Y)=\prod_{p\mid F_n,\ p>Y}p^{v_p(F_n)}.
$$

**结论。** 在固定 $\sqrt2$ 的全部充分晚的位置，有
$$
 \liminf_{n\to\infty}\frac{P^+(|F_n|)}{L_n}\ \ge\ 2,\qquad
 \log R_n(aL_n)\ \ge\ n^{1-a/2-o(1)}\quad(0<a<2). \tag{1}
$$
例如以 $a=1$ 取截断，范数中大于 $L_n$ 的素因子连同重数的乘积至少是 $\exp(n^{1/2-o(1)})$。旧的初等装箱方法在密度一的位置给更大的素因子尺度；(1) 同时约束它的全部例外位置，也适用于下一位恰是 7 的位置。[此前的逐素数装箱](shifted-seven-norm-primes.md)

同一数量级已由 Bugeaud 专门针对平方与整数 $S$-单位之差的工作得到。常数 2 还使用了本轨道的固定平方类，以及在其证明的素理想列表中删去零指数项。下文区分原文陈述与这一步专化。[Bugeaud，定理 1.2、推论 1.3 及 §3.2](https://ems.press/content/serial-article-files/53394?nt=1)

## 一般代数数及前导常数

固定次数 $d\ge2$ 的实代数数 $x$，本原整系数极小多项式 $f$ 首项系数 $a_d>0$。取整数 $b\ge2,q\ge1$，置 $Q_n=qb^n$。允许在每个位置任选整数 $u_n$，只要求 $|u_n-Q_n x|\le C_0$，其中 $C_0$ 固定。设 $F_n=Q_n^d f(u_n/Q_n)$。该数非零，因 $x$ 的极小多项式没有有理根。任意固定数字串的周期平移都是这里的特例，此时 $q=b^h-1,\ u_n=q\lfloor b^n x\rfloor+w$。

令 $G$ 是 $f$ 的分裂域伽罗瓦群，以其对全部 $d$ 个根的作用定义
$$
 \delta_f=\frac{\#\{g\in G:g\text{ 至少固定一根}\}}{|G|}.
$$
一般形式的 (1) 为
$$
 \liminf_{n\to\infty} \frac{P^+(|F_n|)}{L_n}\ge\frac1{\delta_f},
 \qquad \log R_n(cL_n)\ge n^{1-c\delta_f-o(1)}
       \qquad (0<c<1/\delta_f). \tag{2}
$$
误差对满足同一 $C_0$ 的所有分子一致。对二次域 $\delta_f=1/2$。若 $\mathbb Q(x)/\mathbb Q$ 正规，群在所有嵌入上正则作用，$\delta_f=1/d$。若根置换群是自然作用的 $S_3$，六个元素中的恒等及三个对换有不动点，故常数为 $3/2$。

## 一个有界误差和一个对数型

选定 $x$ 的一个不同共轭 $x'$，允许 $x'$ 是复数。取 $K=\mathbb Q(x')$，$\xi=a_d x'$ 是整元素。令
$$
 z=a_d u_n-\xi Q_n\in\mathcal O_K,\qquad
 \gamma=\frac{z}{a_d(x-x') Q_n}.
$$
则 $|\gamma-1|\ll b^{-n}$，且 $\gamma\ne1$。设 $H$ 是 $K$ 类群的某个固定正指数。对充分大的 $n$，$0<|\gamma^H-1|\ll b^{-n}$，因为 $1$ 是有限个 $H$ 次单位根中的孤立点。归一化保留了关于 $n$ 的指数小误差。另一方面 $|N_{K/\mathbb Q}(z)|=a_d^{d-1}|F_n|\ll b^{(d-1)n}$。所有常数只依赖于固定数据。

取固定素数集 $S_0$ 包括整除 $a_dbq$、$\operatorname{disc}(f)$、$[\mathcal O_K:\mathbb Z[\xi]]$ 的素数以及 $\xi$ 的极小多项式判别式的素因子。若 $p\notin S_0$ 且 $p\mid F_n$，则 $K$ 中**恰好一个**位于 $p$ 上方的素理想能整除 $z$，并且它的范数是 $p$。确实，$Q_n$ 模 $p$ 可逆，在该素理想的剩余域中必有 $\xi=a_du_n/Q_n\in\mathbb F_p$。Dedekind–Kummer 定理把它唯一指定为与线性因子 $X-a_du_n/Q_n$ 对应的素理想。即使 $f$ 模 $p$ 有多个不同的根，这一行分子也只占一个根。这就是对数型中每个有理素数只支付一次 $\log p$ 的原因。[Dedekind–Kummer 定理 6.14](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/mit18_785f21_lec6.pdf) · [Lean 中的唯一核及剩余度一的代数步骤](Formal/DecimalBlocks/ShiftedNormRoughPart.lean)

把 $p\le Y,p\notin S_0,p\mid F_n$ 的集合记为 $T$，$t=|T|$。下面得到一个有效且对 $Y,n$ 一致的乘积不等式
$$
 n\ \le\ C^{t+1}\log(2+n)\,(1+\log R_n(Y))
               \prod_{p\in T}\max(1,\log p). \tag{3}
$$

为看清系数对 $t$ 的依赖，把理想 $(z)$ 分为三部分：位于 $S_0$ 上方的素理想幂；上述 $t$ 个小素理想 $\mathfrak p$ 的幂；以及其余素理想幂的乘积 $J$。$N(J)\le R_n(Y)$。对任一非零整理想 $I$，$I^H$ 的生成元可选成 $\pi_I$，使每个嵌入 $\sigma:K\to\mathbb C$ 都满足
$$
 \log|\sigma(\pi_I)|=(H/d)\log N(I)+O_K(1).
$$
事实上任取生成元，将其对数向量减掉这项均值，所得向量在单位对数格张成的超平面内。用一个单位把它移到固定的有界基本平行体即可，复嵌入按局部次数 2 计入乘积公式。故 $h(\pi_I)\ll_K1+\log N(I)$，其中 $h$ 为绝对对数高度。[单位定理及对数嵌入](https://ocw.mit.edu/courses/18-785-number-theory-i-fall-2021/pages/lecture-notes/)

这样，$z^H$ 是各固定素理想的生成元幂、$t$ 个 $\pi_{\mathfrak p}$ 的幂、一个 $\pi_J$、固定基本单位的幂和一个单位根的乘积。所有整数指数的绝对值为 $O(n+1)$，常数与 $Y$ 无关。素理想指数的这一界来自 $\log|N(z)|\ll n+1$。对单位指数，每个嵌入的 $|\log|\sigma(z)||\ll n+1$，因为所有嵌入至多 $O(b^n)$ 而绝对范数至少为 1。平衡过的生成元的带重数对数绝对值之和也为 $O(n+1)$，可由 $\sum v_{\mathfrak p}(z)\log N(\mathfrak p)=\log|N(z)|$ 看出。最后在固定的单位对数格基底上反解系数即可。$\gamma^H$ 再除以 $(a_d(x-x')q)^H b^{Hn}$，增加固定个数的底数，所用合成数域 $\mathbb Q(x,x')$ 固定。

在 Matveev 的乘积减一型估计中，若底数数目为 $m$，次数 $D$ 固定，指数绝对值不超过 $B$，可取因子 $C_D^m(m+1)^{5.5}(1+\log(mB))$ 乘以各底数的修正高度 $\max(Dh(\alpha),|\log\alpha|,0.16)$ 来控制 $-\log|\gamma^H-1|$。复底数取主值对数，虚部至多 $\pi$。本题 $m\le t+O(1),\ B\ll n+1$，也有 $t\ll n+1$。每个小素数的高度因子为 $O(1+\log p)$，$J$ 的因子为 $O(1+\log R_n(Y))$。与 $|\gamma^H-1|\ll b^{-n}$ 比较，固定次幂 $(m+1)^{5.5}$ 可吸收到 $C^{t+1}$，即得 (3)。这里用到了底数数量上的单指数常数，若误用含 $m!$ 的较粗版本，会丢失 (2) 的尺度。[Matveev 原文](https://www.mathnet.ru/eng/im314) · [Bugeaud–Mignotte–Siksek 定理 9.4 的实、复数版本](https://samirsiksek.github.io/siksek.github.io/papers/fibannalsfinal.pdf)

## 由素数分裂型得到 (2)

$T$ 的所有素数属于 $f$ 模 $p$ 有根的集合。由 Chebotarev 密度定理及素数定理，至 $Y$ 的这类素数个数是 $(\delta_f+o(1))Y/\log Y$。于是
$$
 \log\!\left(C^{t+1}\prod_{p\in T}\max(1,\log p)\right)
 \le (\delta_f+o(1))\,\frac{Y\log\log Y}{\log Y}.
$$
取 $Y=cL_n$，右端为 $(c\delta_f+o(1))\log n$。将它代回 (3)，先得 $1+\log R_n(Y)\ge n^{1-c\delta_f-o(1)}$，在指数为正时可以吸收加项 1。这给出 (2) 的第二式。因而每个固定 $c<1/\delta_f$ 在所有充分大的位置都有某个超过 $cL_n$ 的素因子，再令 $c$ 上升到 $1/\delta_f$ 即得第一式。对 $\sqrt2$，只需模 8 简化剩余类 $1,7$ 的素数定理。[Chebotarev 定理与根置换](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/cheb.pdf)

## 固定素数池在每个位置的总对数

对一个固定有限素数集 $S$，还有较强的无速率结论
$$
 \log\big[|F_n|\big]_S=o(n),\qquad
 \log\big(|F_n|/[|F_n|]_S\big)=(d-1)n\log b+o(n). \tag{4}
$$
这里 $[m]_S$ 是 $m$ 的 $S$ 部分。此式可直接从 Bugeaud–Evertse–Győry 的命题 3.1 得到。把 $S$ 扩大以包含 $qb$ 的全部素因子，写 $(u_n,Q_n)=g(v,W)$，其中 $v,W$ 互素。将该命题用于次数 $d+1$ 的无重根二元型 $G(X,Y)=Y^{d+1}f(X/Y)$，得
$$
 \frac{|F_n|}{[|F_n|]_S}=\frac{|G(v,W)|}{[|G(v,W)|]_S}\gg_{f,S,\epsilon} W^{d-1-\epsilon}.
$$
这里 $g,W$ 的全部素因子已经在 $S$ 中。又 $W^d|f(v/W)|\ll W^{d-1}/g$，因为 $|v-xW|\le C_0/g$，其余共轭因子均为 $O(W)$。结合可得 $g\ll W^\epsilon$，所以 $\log W=n\log b+o(n)$。再用 $|F_n|\ll b^{(d-1)n}$ 收尾。返回原来的较小 $S$ 时其 $S$ 部分也满足同一上界。[Bugeaud–Evertse–Győry，命题 3.1](https://irma.math.unistra.fr/~bugeaud/travaux/BuEvGy-AAdef.pdf)

## 与指定数字的联系

令 $Z_n=u_n+\sqrt2Q_n$，以固定十进制词 $w$ 的平移构造 $u_n,Q_n$。若当前词命中，则 $Z_{n+h}=10^h Z_n$，上述大素因子的素理想可原方向出现在下一项。若未命中，则任何同时整除两项的素理想必整除 $Z_{n+h}-10^h Z_n=(10^h-1)(W_n-w)$，它的下方有理素数被一个与 $n$ 无关的常数限制。因此 (1) 给出**每次真实命中**所必有的、增长门槛明确的同向素因子。对候选时刻先要求同向，才能排除共轭方向的虚假公因子。以上尚未证明同一目标的这类匹配对在无穷多处出现。[相邻范数及合数的数位判据](shifted-norm-word-primes.md)

Lean 核验了选取另一共轭后的精确误差恒等式、剩余域由指定纯量生成时素理想核的唯一性与剩余度一的代数步骤，以及从乘积预算转到 $n$ 次幂下界的不等式。对下文 Pell 行还验证了略去较小十进幂的精确误差、共轭比之差、相应整数的 2 进含量，以及分子为奇数时范数也为奇数。类群、单位格、实位及 2 进对数型、素数分裂密度与二元型的既有估计按引文使用。[Lean 源码](Formal/DecimalBlocks/ShiftedNormRoughPart.lean)

## 既有最大素因子界及适用范围

* **两种固定幂次。** 对 $F_n=u_n^2-162\cdot10^{2n}$，把 $2n=3k+r$，有 $F_n=u_n^2-(162\cdot10^r)(10^k)^3$，其中 $r=0,1,2$。Bugeaud 关于 $aX^m+bY^l$ 的固定指数结果（$m=2,l=3$）在互素输入下给 $P^+\gg\log\log\max(|X|,|Y|)$，在这里对应 $\gg\log n$。互素化时对 $p=2,5$，从两底数分别提取 $p^{3j}$ 与 $p^{2j}$ 的最大共同加权幂；差只多出因子 $p^{6j}$。剩下至少一方的指数分别小于 3 或 2，把这边的固定小幂移入系数即可。所提取的 $p^{3j}$ 整除 $\gcd(u_n,10^n)=\exp(o(n))$，故高度仍为 $\exp(\Theta(n))$。可变指数版本在相应的互素条件下给 $\gg\log(2n)$；这里 $u_n$ 未必与 10 互素，不能无条件直接套用该版本。平方减立方的式子本身不是齐次三次二元型。[Bugeaud 1998 原文](https://www.sciencedirect.com/science/article/pii/S0764444298800268) · [Bugeaud 后续原文定理 5、6](https://publi.math.unideb.hu/paper/588/download/10_5486_PMD_2000_2290.pdf)
* **固定齐次三次型。** 取 $G(X,Y)=Y(X^2-2Y^2)$ 并原始化。在 Bugeaud–Evertse–Győry 定理 2.5、2.10 的有效 $S$ 部分估计里，分母代价含 $(P\prod_{p\in S}\log p)^{[K:\mathbb Q]}$，本例分裂域次数为 2。选 $S$ 含全部实际出现的小素数和固定基底素数，且 $\log|G(v,W)|\asymp n$（由 (4)）。分裂素数密度 $1/2$ 使直接代入的移动门槛在 $L_n$ 尺度上给出系数 1 的下界。其推论 7.1 已给同阶的迭代对数最大素因子界，常数依赖于形式。[Bugeaud–Evertse–Győry，定理 2.5、2.10 及推论 7.1](https://irma.math.unistra.fr/~bugeaud/travaux/BuEvGy-AAdef.pdf)
* **平方减整数 $S$-单位。** Bugeaud 的 2025 年在线论文（2026 年卷期）的推论 1.3 对 $x^2-\prod q_j^{a_j}$ 直接给同阶的迭代对数下界，适用于 $x$ 与基底素数互素。定理 1.2 的式 (1.3) 明写的代价含 $(\prod\log p)^2$。在本轨道，令 $g=\gcd(u_n,9\cdot10^n)$，用 (4) 得 $\log g=o(n)$，因此 $2,5$ 在约分后的分母仍出现，且 $3\nmid u_n$。约分后的分子与 $T=\{2,3,5\}$ 互素，平方差中被减项的无平方因子部分恒为 2。在该论文 §3.2 式 (3.2) 中去掉主因子 $x-\sqrt2 Q_2$ 的素理想指数为零的项。对 $p\notin T$，若其两个共轭素理想同时出现，则 $p\mid x$ 且 $p\mid 2Q_2$，与互素性矛盾，故每个实际的 $p$ 至多留一项。在本例数域类数为 1。于是该证明里 $s'\le 2s$ 的上界可改用每个 $p$ 一项，修正高度乘积只付一次 $\prod\log p$。再只计算分裂素数即可得到 (1) 的常数 2 及移动粗部指数。这是该证明对固定轨道的专化，原文推论 1.3 以依赖 $T$ 的隐常数表述。[Bugeaud，式 (1.3)、(3.2)、(3.3)](https://ems.press/content/serial-article-files/53394?nt=1)
* **其他次数。** 2026 年关于任意完全幂减整数 $S$-单位的预印本覆盖两项式；数字表示文献中，稀疏数位的整数也已有这组迭代对数的最大素因子下界。这里对任意不可约 $f$ 的表述用到了指定的次数一素理想及共轭近似，文献对照尚未判定这个一般表述的优先性。[Bugeaud 的完全幂预印本](https://arxiv.org/abs/2604.27490) · [Bugeaud–Kaneko，定理 1.1](https://irma.math.unistra.fr/~bugeaud/travaux/NonzeroSunitsRev.pdf)

## 短滞后 Pell 行的逐行界

取 $i\ge0,d\ge1,m=i+d$，$Q=10^i(10^d-1)$。令 $u$ 是与 $Q$ 互素的整数，$|u-\sqrt2 Q|\le C_0$，$D=|u^2-2Q^2|$。每个完全既约的真实短滞后命中都满足这一条件。令 $R(Y)$ 是 $D$ 中大于 $Y$ 的全部素因子幂乘积，$T=\{p\mid D:p\le Y,\ p\notin\{2,5\}\}$，$t=|T|$。如下估计在每行成立
$$
 m=i+d
 \ \ll\ C^{t+1}\log(2+m) (1+\log R(Y))
        \prod_{p\in T}\max(1,\log p). \tag{5}
$$
仍只分解 $z=u+\sqrt2 Q$。由 $\gcd(u,Q)=1$，奇素数若整除其范数就不能整除 $Q$，故每个 $p\in T$ 仍只占一个分裂素理想。所有嵌入的对数大小与各生成元的指数均为 $O(m)$。第一次选择 $z/(2\sqrt2\,10^m)$：这是 $1-10^{-d}+O(10^{-m})$，且不等于 1，因为 $u=\sqrt2\,10^i(10^d+1)$ 不可能为整数。在 $d$ 大时对数型给 $d$ 的上界；有界的 $d$ 被常数吸收。第二次选择 $z/(2\sqrt2 Q)=1+O(10^{-m})$，其误差也非零。在同一分解中只增加一个有理底数 $1-10^{-d}$，其高度 $O(d)$。Matveev 的估计还控制 $m/(d+1)$。这里 $\mathbb Z[\sqrt2]$ 为主理想环，可以直接取 $H=1$。

两个实位估计分别控制 $d$ 和 $m/(d+1)$。为得到 (5) 的全部 $m$，在 $i\ge1$ 时另取 $K=\mathbb Q(\sqrt2)$ 的唯一 2 进素位，写共轭为上横线、赋值归一化为 $v(2)=1$。这时 $u$ 是奇数，$v(\bar z)=0$，$v(Q)=i$，故
$$
 v\!\left(\frac{z}{\bar z}-1\right)
 =v\!\left(\frac{2\sqrt2 Q}{\bar z}\right)=i+\tfrac32.
$$
用同一份 $z$ 的素理想生成元分解，取其与共轭之比。每个 $p\in T$ 只给一个底数 $\pi_{\mathfrak p}/\bar\pi_{\mathfrak p}$，高度 $O(\log p)$。所有大素因子合并后的底数 $\pi_J/\bar\pi_J$ 高度 $O(1+\log R(Y))$、指数为 1，可连同它的可能取值 1 一起写入。因 $|N(z)|\ll10^m$ 及生成元指数为 $O(m)$，下述定理中余下的修正对数不超过 $O(\log(2+m))$。Yu 的固定 2 进对数型界（Bugeaud 定理 2.2）对底数总数 $l$ 的因子为 $C_K^l 2^{[K:\mathbb Q]}$，故给出 (5) 右边对 $i$ 的上界。实位已控制 $d$，合并即得。$i=0$ 时实位第一项已足够。[Yu 定理的具体形式，Bugeaud 定理 2.2 及 §3.2](https://ems.press/content/serial-article-files/53394?nt=1#page=5)

再用分裂素数密度 $1/2$，得到
$$
 \liminf_{m\to\infty}\frac{P^+(D)}{L_m}\ge 2,\qquad
 \log R(aL_m)\ge m^{1-a/2-o(1)}\quad(0<a<2). \tag{6}
$$
$10^d-1$ 的素因子允许随行改变，超出平方减固定整数 $S$-单位定理的假设。仅用两个实位估计也能给前导常数 1，2 进估计将两段时间长度都纳入 (5)。该逐行尺度仍远低于压低组内命中个数所需的素因子规模，尚不能用它证明候选素数步长上的无条件幂次节省。
