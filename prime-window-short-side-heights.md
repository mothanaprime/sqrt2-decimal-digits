# 短差范数的平方自由核至少有多大

对整数 $j\ge0,h\ge1$，设 $U=10^h-1$、$Q=10^jU$、$X=j+h+2$。取整数 $p$ 满足 $|p-\sqrt2 Q|\le1$，将未约分的有号范数唯一写成
$$
                         p^2-2Q^2=s y^2 ,
$$
其中 $y>0$，$s$ 是带符号的无平方因子整数。存在可有效计算的绝对常数 $c>0$ 使
$$
 |s|\ \ge\ c\min\left\{\frac{X}{(\log X)^3},
             \frac{X^2}{(h+1)^2(\log X)^4}\right\}.                    \tag{1}
$$
这里不要求误差达到 $1/N$、短边由长素数边产生，或分数 $p/Q$ 已约分。若 $j\ge N^\beta$、$h\le N^\gamma$、$j+h\le N$、$0<\gamma<\beta\le1$，则有 $|s|\ge N^{\min(\beta,2\beta-2\gamma)-o(1)}$。特别是项目中的 $j\ge N^{3/4}$、$h\le N^{1/4}$ 给出 $|s|\gg N^{3/4}/(\log N)^3$。

## 在可变二次域中平衡一个因子

取 $K=\mathbb Q(\sqrt s)$，$s=1$ 时取 $K=\mathbb Q$。负 $s$ 使用复嵌入。令 $S$ 为全体无穷位及 2、5 之上的素位，令
$$
       w=p+y\sqrt s,\qquad u=w/10^j,\qquad z=\frac{u}{\sqrt2 U}.
$$
两个因子的乘积 $(p+y\sqrt s)(p-y\sqrt s)=2Q^2$ 完全确定。$u$ 在 $S$ 外整，且其 $S$ 外理想范数 $N_S(u)\le U^2$。二次域时由 $N_{K/\mathbb Q}(w)=2Q^2$ 直接得到；$s=1$ 时两个有理整数的乘积仍给相同上界。$10^j$ 是 $S$ 单位。

由 $Q\ge9$ 与误差上界可得 $p>0$、$|p+\sqrt2Q|\le4Q$、$|y\sqrt s|\le2\sqrt Q$。所以
$$
                     0<|z-1|\le (1+2\sqrt Q)/(\sqrt2 Q).
$$
若 $p+y\sqrt s=\sqrt2 Q$，代入 $(y\sqrt s)^2=p^2-2Q^2$ 并消去即得 $p=\sqrt2 Q$，矛盾。这里没有把 $z$ 升到随域变化的幂。$w$ 的所有共轭绝对值均为 $O(Q)$，故绝对对数高度 $\mathrm h(u)\ll X$。

用 $R_K,h_K,R_S$ 表示调节子、类数、$S$ 调节子，实单位秩为零时普通调节子取 1。置 $T=1+\sqrt{|s|}\log(2|s|)$。二次域判别式绝对值至多 $4|s|$。解析类数公式给 $h_KR_K\ll T$：相应非主二次特征的 $L(1,\chi)\ll\log(2|\operatorname{disc}K|)$，可将级数截到一个完整周期，再分部求和，余尾为 $O(1)$。此外 $h_K\ge1$，实二次基本单位的对数有绝对正下界，因此 $h_K+R_K\ll T$。$R_S\le h_KR_K\prod_{\mathfrak p\mid10}\log N\mathfrak p\ll T$；此处至多四个有限素位，每个范数至多 25。有理数域时这些参数都是绝对常数。[Bugeaud–Győry，引理 3 及公式 (18)](https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7416.pdf#page=8) · [Louboutin，二次域类数公式](https://www.impan.pl/shop/en/publication/transaction/download/product/86863)

Győry–Yu 引理 3 取幂指数 1，给出 $u=v\xi$，其中 $\xi$ 是 $S$ 单位，$\mathrm h(v)\ll h+1+h_K+R_K\ll h+1+T$。取该文引理 2、5 的基本 $S$ 单位 $\epsilon_i$。秩至多 5，满足
$$
 \prod_i\max(1,\mathrm h(\epsilon_i))\ll1+R_S\ll T,
 \qquad \xi=\zeta\prod_i\epsilon_i^{n_i},\qquad
 \max_i |n_i|\ll X+T .
$$
末式来自基本单位的局部对数矩阵之逆，其条目有只依赖次数、$|S|$ 的上界，乘上 $\xi$ 的局部对数向量即可。各局部对数绝对值至多 $[K:\mathbb Q]\mathrm h(\xi)$，而 $\mathrm h(\xi)\le\mathrm h(u)+\mathrm h(v)$。$\zeta$ 是单位根。[Győry–Yu，引理 2、3、5](https://www.impan.pl/shop/publication/transaction/download/product/83173#page=10)

于是
$$
          z=\frac{\zeta v}{\sqrt2 U}\prod_i\epsilon_i^{n_i}.
$$
全部底数属于次数至多 4 的域 $K(\sqrt2)$。最后那个系数 $\zeta v/(\sqrt2 U)$ 的幂指数为 1，高度 $O(h+1+T)$。使用 Győry–Yu 命题 4 的复数乘积形式。其 $A_i$ 可取 $\max(4\mathrm h(\epsilon_i),\pi)$，系数对应 $A_{\rm end}=O(h+1+T)$；这些参数的乘积为 $O(T(h+1+T))$。可以把参数 $B$ 取为足够大的绝对常数乘 $(X+T+2)^2$，同时覆盖 $\max |n_i|$ 与该命题的附加下界。底数允许有零指数，乘积已证异于 1，且对负 $s$ 使用的复数分支正是该命题覆盖的情形。结合上面的 $|z-1|$ 得
$$
                     X\ll T(h+1+T)\log(2+X+T).                       \tag{2}
$$
这是对次数、位数固定的对数型定理的一次应用，常数不随 $s,j,h$ 变化。[Győry–Yu，命题 4 及其复数对数证明](https://www.impan.pl/shop/publication/transaction/download/product/83173#page=13) · [Matveev，原始对数型定理](https://www.mathnet.ru/eng/im314)

若 $|s|>X$，(1) 直接成立；其余情形 $T\ll\sqrt{|s|}\log X$、$\log(2+X+T)\ll\log X$。式 (2) 化为
$$
 X\ll |s|(\log X)^3+(h+1)\sqrt{|s|}(\log X)^2 .
$$
两项中至少一项达到左端的一个固定比例，即得 (1)。

## 固定短差的二次下界

还有绝对有效常数 $c_1,C_1>0$ 使
$$
             |s|\ge c_1 e^{-C_1 h}\frac{X^2}{(\log X)^4}.            \tag{2a}
$$
因此同一个固定 $h$ 的所有命中均有 $|s|\gg_h X^2/(\log X)^4$；甚至 $h=o(\log X)$ 时也有 $|s|\ge X^{2-o(1)}$。

这次把整除 $10U$ 的全体素位和无穷位都列入 $S'$。$w/Q$ 本身就是 $S'$ 单位，高度 $O(X)$。对 $z=(w/Q)/\sqrt2$ 应用同一个复数对数型，现在最后一个底数只含 $1/\sqrt2$ 与一个单位根，高度绝对有界。以下核查扩大 $S'$ 的代价。设 $m=|S'|$。若 $U$ 有 $t$ 个不同的素因子，则 $t!\le U$，从而 $m\log(2m)=O(h+1)$；每个有理素数上方至多两个素位。$\sum_{\mathfrak p\mid10U}\log N\mathfrak p\ll h+1$，所以 $R_{S'}\ll T e^{O(h)}$。Bugeaud–Győry 引理 1 中基底高度乘积的系数和逆矩阵各条目至多 $\exp(O(m\log(2m)))$；用该文对次数 $\le2$ 的非扭元高度下界，将高度因子统一提升到 $\max(4\mathrm h(\epsilon_i),\pi)$ 也只多付 $e^{O(m)}$。故基底参数乘积 $\ll T e^{O(h)}$，指数绝对值 $\ll X e^{O(h)}$。Győry–Yu 命题 4 的 $c_{21}(n,d)$ 在 $d\le4,n\le m$ 时至多 $e^{O(m)}$。其附加参数条件允许 $B=e^{O(h)}(X+T+2)^{O(1)}$。代入并用 $|z-1|\ll Q^{-1/2}$ 得
$$
            X\ll e^{O(h)}T\big(h+\log(2+X+T)\big).
$$
当 $|s|\le X^2$ 时，$T\ll\sqrt{|s|}\log X$，且括号至多 $O((1+h)\log X)$，即得 (2a)；$|s|>X^2$ 直接满足。[Bugeaud–Győry，引理 1 的常数和公式 (18)](https://matwbn.icm.edu.pl/ksiazki/aa/aa74/aa7416.pdf#page=5) · [Győry–Yu，命题 4 的常数和参数条件](https://www.impan.pl/shop/publication/transaction/download/product/83173#page=13)

对素因子的一个后果是：取 $\theta=\min(\beta,2\beta-2\gamma)>0$，上述每条晚短边都含有以奇数指数出现、大小至少 $(2\theta-o(1))\log N$ 的素因子。事实上，约去 $\gcd(p,Q)$ 的平方不改变 $s$。任何奇素数 $l\mid s$ 处，既约分母可逆，2 是模 $l$ 的平方，故 $l\equiv1,7\pmod8$。这两个既约剩余类中的素数在 $z$ 以内的对数和为 $(1/2+o(1))z$，将它与 $\log|s|\ge(\theta-o(1))\log N$ 比较即可。对 $h=o(\log X)$，以 (2a) 同理得大小至少 $(4-o(1))\log X$ 的奇重素因子。相关文献中 Bugeaud 估计 $x^2$ 与给定有限素集支撑的整数之差的最大素因子；这里的结论控制奇数重数部分，且允许 $10^h-1$ 带入变化的素数。[Bugeaud，On the difference between squares and integral S-units](https://doi.org/10.4171/pm/2145)

## 一个短边平方类就能限制哪些原行

取 $D=\lfloor N^{1/4}\rfloor$。考虑一个实际同号素数矩形，短边从 $I,E$ 出发，长度 $g,h\le D$，桥长 $b=E-I\le H$ 且 $b>Y/2\gg D$。称两短边不平行，指普通有理斜率 $p_L/Q_L\ne p_R/Q_R$。任取全表一个可事后选择的、至多 $M$ 个有号平方类的池。对一条原素数行，只要求它参加一个不平行矩形，其中**某一侧**在池内，且该侧的既约斜率分母的非 $2,5$ 部分 $B_0$ 满足
$$
      B_0/\gcd(B_0,10^{\text{另一侧跨度}}-1)\le N/2 .                 \tag{3}
$$
则对每一个候选 $q$，这些原行在 $r-1$ 个标签上的组平均为
$$
                O_\beta\!\left(N^\beta+M(1+H/k)\right)
                \qquad (1/4<\beta<1).                                \tag{4}
$$
例如 $M\le N^{1/2-\varepsilon}$ 时可得固定幂次节省。池在所有形状间共用，另一侧可落在任意类。若池内侧跨度为 $v$、另一侧为 $w$，则 $B_0\mid10^v-1$；因此 $v\mid w$ 或 $v-\gcd(v,w)<k$ 都足以保证 (3)，后一个断言用商至多 $(10/9)10^{v-\gcd(v,w)}$。

删去起点早于 $N^\beta+D$ 的原行，每滞后成本 $O(N^\beta+D)$。余下矩形的两侧短边起点均至少为 $N^\beta$。先前的定量子空间定理推导说明，每个平方类在全体这些晚短差上仅给出绝对有界个不同有理斜率。这一步只控制斜率数，斜率可来自许多不同形状。[可移动平方类的全局斜率界](prime-window-short-squareclasses.md)

若右侧在池内，写其既约斜率 $r_0=A/B$，$m=\max(v_2(B),v_5(B))$。右侧表示保证 $m\le E$。若 $m\le I$，则 $Q_Lr_0$ 的分母整除式 (3) 的商。又 $Q_L\le Q_R$ 及 $p_R=Q_R r_0$ 给
$$ |p_L-Q_Lr_0|<2/N . $$
分母小于等于 $N/2$ 时，这个量只能为零，与不平行矛盾。因此 $m>I=E-b$，原行右端无论是哪一列，均在 $[m,m+H+D]$ 内。

若左侧在池内，令 $J(r_0)$ 为全部所考虑的晚短边中具有该斜率的最晚起点，允许任意长度 $1\le u\le D$。若 $J(r_0)\ge E+h$，最晚见证分母至少为 $10^{J(r_0)}$，大于 $Q_R$，故 $|p_R-Q_Rr_0|<2/N$。此时 $E\ge I$ 已消去斜率分母的全部 $2,5$ 部分，用 (3) 再得两边平行，矛盾。所以 $I\le J(r_0)<I+H+D$，原行左端在 $[J(r_0)-H-D,J(r_0)+D]$ 内。两种情况各给至多 $O(M)$ 个统一时间区间。固定原长滞后时，既约素数行的不同起点至少相距 $k$，右端亦然。在这些区间中计数，再恢复早段，就得到 (4)。[原行间距](unit-window-lifts.md)

(1) 对全部短边给出大小下界。(4) 的计数需要单侧的数量和分母条件；任一条件都不能从 (1) 直接推出。关于所有大平方类对能共同见证多少条原始素数行，仍缺乏上界。

[Lean 文件](Formal/DecimalBlocks/PrimeWindowShortSideHeights.lean)核验了复数分裂因子给出的非零性、无穷位误差、(2) 之后的两项不等式反演，以及 (3) 中的误差传递和整分母判定。$S$ 单位基、调节子、复数对数型、素数算术级数和斜率计数采用上述书面证明。
