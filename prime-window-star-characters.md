# 同端真素数行的短弦范数、分裂素因子与父素数差

在 $N=10^k$、$r=\lfloor N^{1/10}\rfloor$ 的一组中，固定候选素数 $q\asymp N^{2/5}$ 以及右端 $E$。每个实际标签 $t$ 给出
$$
 Q_t=10^E-10^{E-qt},\quad |p_t-\sqrt2Q_t|<1/N,\quad
 F_t=p_t^2-2Q_t^2=\sigma_t\ell_t,
 \quad 1/(10N)\le |p_t-\sqrt2Q_t|.
$$
$\ell_t$ 是有理素数。只看一个整数标签区间 $a\le t\le b$，其中 $a<b$。将任意两个不同顶点按分母递增取差，得短弦 $(P,Q)$，其中 $Q>0$；充分大尺度时 $P>0$。置
$$
 \mu=(P,Q),\quad A=P/\mu,\quad B=Q/\mu,\quad
 R=A^2-2B^2,\qquad f=10^{E-qb}(10^q-1).
$$
$R$ 是**完整的既约有号范数**；其有号平方自由核等于原始短弦的有号平方自由核。每个 $f\mid Q$ 且 $|P-\sqrt2Q|<2/N$。若只假定两个父误差有相同符号，常数 2 可改成 1。

## 某个奇素数在真实父素数差中出现几次

对任意奇素数 $h\mid R$，
$$
  v_h(F_i-F_j)=v_h(\mu)=v_h(10^{q|t_i-t_j|}-1).                    \tag{1}
$$
这里比较的是**有号**父范数，两父行允许异号。由 $(A,B)=1$ 及 $A^2\equiv2B^2\pmod h$，$h\nmid 2AB$，并且 2 在模 $h$ 下为平方，故 $h\ne5$。又有
$$
  0<|\mu^2 R|=|(P-\sqrt2Q)(P+\sqrt2Q)|
   \ll 10^{E-qa}/N<\min(\ell_i,\ell_j).
$$
最后一步用 $\ell_j\asymp10^E/N$ 及 $q\to\infty$，故 $h$ 不会是这两个私有素数之一。以较小分母的父行为 $j$，直接展开给
$$
  (F_i-F_j)/\mu=2(Ap_j-2BQ_j)+\mu R .
$$
若 $h\mid Ap_j-2BQ_j$，平方并使用 $A^2\equiv2B^2$ 得 $h\mid 2B^2 F_j$，矛盾。于是左侧与 $h$ 互素；又 $h\nmid B$ 且 $Q=10^{E-q\max(t_i,t_j)}(10^{q|t_i-t_j|}-1)$，即得 (1)。对任意奇正因子 $L\mid R$，特别有
$$
 \gcd(L,|F_i-F_j|)=\gcd(L,10^{q|t_i-t_j|}-1).
$$
所以若 $\operatorname{ord}_h(10)>r$ 且 $q\nmid\operatorname{ord}_h(10)$，父素数差必须避开 $h$。一般的偶素数没有 (1) 的等式；若某本原 Pell 范数为偶数，则其中 2 的赋值恰为一。下述晚短弦的全部 $R$ 实际上都是奇数。

在模 $h$ 的两个分裂根中，某个 $u^2=2$ 满足 $p_i-uQ_i=p_j-uQ_j=c\pmod h$。$c\ne0$ 由 $h\nmid F_j$ 得到，于是 $F_i=c^2+2cuQ_i\pmod h$。对固定锚点 $j$ 的所有含 $h$ 的短弦，最多有两个这样的非退化仿射函数（每个根一个）。若另一端的有号父素数只占 $B_h$ 个模 $h$ 剩余类，那么对应标签在模 $o_h=\operatorname{ord}_h(10^q)$ 下至多占 $2B_h$ 个类，因而这些真实父行至多 $2B_h(1+r/o_h)$ 条。这一计数同样适用于共线点。

还有一个跨组结论。记 $C_q=\operatorname{lcm}_{1\le u< r}(10^{qu}-1)$，$C_*=\operatorname{lcm}_{1\le u<r}(10^u-1)$。对两个不同候选素数 $q,q'>r$，有
$$
 (C_q,C_{q'})=C_* .
$$
因为 $h^e$ 同时整除两个最小公倍数时，10 的模 $h^e$ 阶同时整除 $qu,q'v$（某些 $1\le u,v<r$），而 $(qu,q'v)=(u,v)$。反向整除显然。因此 $C_q/C_*$ 两两互素，且 $\log C_q\ll qr^2$、$\log C_*\ll r^2$。若跨一批组重复出现一个有号平方类 $s$，令 $s_0$ 为 $|s|$ 的奇数部分并去掉与 $C_*$ 共有的素因子。各组中该类真实弦的父素数差与 $s_0$ 的最大公共贡献均整除 $(s_0,C_q/C_*)$。在任何 $L$ 个不同的这类组里，至少一半的组具有 $\log(s_0,C_q/C_*)\le2\log(s_0)/L$，这在组内对所有属于该类的弦同时成立。

## 完整范数的一层素数幂能被多少条方向共用

两条短弦记作 $(P_i,Q_i)$、$(P_j,Q_j)$，其斜率不同（具有同一斜率的多条弦先挑一条）。令
$$
 D_{ij}=(P_i Q_j-P_j Q_i)/f\in\mathbf Z\setminus\{0\},\quad
 T=\max\left(1,\frac{4\cdot10^{q(b-a)}}{N(10^q-1)}\right).
$$
$Q/f<10^{q(b-a)}/(10^q-1)$，消去两弦共同的 $\sqrt2$ 后得 $|D_{ij}|\le T$。假设奇素数幂 $h^e$ 同时整除 $R_i,R_j$。分母 $B_i,B_j$ 在该模数下可逆，$A_i/B_i,A_j/B_j$ 各为 2 的平方根。若两者为同一根，则 $h^e\mid D_{ij}$。该结论也允许 $h\mid f$。令 $k_i=Q_i/f$，由 $B_iP_i=A_i f k_i$ 得整恒等式
$$
 B_i B_j D_{ij}=f k_i k_j(A_i B_j-A_j B_i),
$$
可以用 $B_iB_j$ 的可逆性直接约掉。

设某个奇 $L\ge1$ 整除 $n\ge3$ 条不同方向的全部 $R_i$。同一层 $h^e\mid L$ 的两个平方根把 $n$ 条方向分为两组，至少 $m_n=\lfloor(n-1)^2/4\rfloor$ 对处于同一组。这对每个 $h^e$ 分别计数，给出
$$
 L^{m_n}\ \bigm|\ \prod_{i<j}D_{ij},\qquad
 L^{m_n}\le T^{\binom n2}.                                           \tag{2}
$$
因而当 $L>T^{2+1/u}$、$u\ge1$ 为整数时，最多有 $2u$ 条方向携带 $L$（若有更多，取 $n=2u+1$）。特别是**一个大于 $T^3$ 的奇复合因子也最多给两条方向**；其最大素因子可以远小于 $T$。对单个素数幂 $h^e>T$ 则直接由两种根得到同样的两方向上限。

选取至多 $M$ 个 $L>T^{2+1/u}$ 的奇整数，可依 $q,E$ 和已经观察到的全部行选择。若某个非共线的真实父行子集的**每条两点弦**的完整本原范数都含其中至少一个因子，则其方向数至多 $2uM$，故其大小至多 $2uM+1$。这里用了 Ungar 对 $v$ 个非共线平面点至少有 $2\lfloor v/2\rfloor$ 个方向的定理。使用全标签区间并对 $E$ 求和，这个真实子类的每组平均至多 $O(N(uM+1)/r)$（每端点计所选的一个最大子集）。若只覆盖部分弦，且任一所涉直线至多含 $s$ 个真实顶点，则每个顶点至多有 $2uM(s-1)$ 个被覆盖邻居。余下素因子可以随弦完全改变，所以这些计数适用于有号平方类两两不同的配置。若指定某些因子必须来自奇数次素因子，用平方自由核代替 $R_i$ 仍成立。[Ungar，1982](https://doi.org/10.1016/0097-3165(82)90045-0) · [完整平方类池与深共线分支](prime-window-short-squareclasses.md)

## 不同真实方向迫使最小公倍数增长

取 $m$ 条不同方向的短弦。记 $R_i^\mathrm{odd}$ 为 $|R_i|$ 的奇数部分，$L_0=\operatorname{lcm}_i R_i^\mathrm{odd}$。对每个奇素数 $h$ 和每一层 $e\ge1$，设 $n$ 条弦的 $R_i$ 含 $h^e$，按两根分成 $n_+,n_-$。有
$$
 (n-2)_+\le\binom{n_+}2+\binom{n_-}2.
$$
将 $(n-2)_+\log h$ 对所有层累加，右边至多是 $\sum_{i<j}\log|D_{ij}|$。因此
$$
 \sum_i\log R_i^\mathrm{odd}\le 2\log L_0+\binom m2\log T .         \tag{3}
$$
计数对象是每一层素数幂，只数根基会遗漏高次幂。对于单个 $h>T$，任取不同方向上高于此阈值的分裂素理想，每个定向素理想至多被选一次，底素数至多两次。

令 $I=E-qb\to\infty$，$q(b-a)+k=o(I)$。每条短弦的分母有形状 $10^i(10^w-1)$，$I\le i\le I+q(b-a)$、$w\le q(b-a)$。对 $a/b=P/Q$ 的既约表示，Ridout 的乘积不等式是 $|a-\sqrt2 b|\,b\,|ab|_2|ab|_5\gg_\epsilon b^{-\epsilon}$。因 $|ab|_2|ab|_5\le (10^w-1)/b$，得
$$
 |a-\sqrt2 b|\gg_\epsilon b^{-\epsilon}/(10^w-1),\qquad
 \mu=|P-\sqrt2Q|/|a-\sqrt2b|=10^{o(I)} .
$$
任意固定 $\epsilon>0$ 的常数对全部弦统一，遂有 $b=10^{(1+o(1))I}$，$\log|a^2-2b^2|=(1+o(1))I\log10$，且 $10^{I-o(I)}\mid b$ 的准确含义是存在 $J=I-o(I)$ 的非负整数使 $10^J\mid b$（可对所有这些弦取同一 $J$）。因此 $a$ 与 10 互素，$R_i$ 与 10 也互素。据 (3)，若 $m\log(2T)=o(I)$，则
$$
               \log L_0\ge(\tfrac12-o(1))\,m I\log10 .              \tag{4}
$$
这容许 $m$ 随尺度增长。中央端点 $E\asymp N$ 时，在全标签跨度 $O(H)$ 下可取全部 $m\le r$ 个互异方向，或同端全部 $m\le r^2$ 个互异方向，因为 $r^2H=o(N)$。[Ridout，1958](https://www.cambridge.org/core/journals/mathematika/article/abs/padic-generalization-of-the-thuesiegelroth-theorem/184D2F54BF73AA6628E3066DE70172A3) · [本项目中同一乘积不等式的证明与具体有限位](prime-window-exact-height-ridout.md)

在同一 $q$ 中对每条弦取 $g_i=(R_i^\mathrm{odd},|F_{i_1}-F_{i_2}|)$，由 (1) 有 $g_i\mid C_q$。因 $R_i^\mathrm{odd}\mid C_q\operatorname{lcm}_j(R_j^\mathrm{odd}/g_j)$，去掉各自与对应父素数差的最大公因子后，式 (4) 的右侧只需再减 $\log C_q\ll qr^2$。若所有弦的标签差至多 $b-a$，还可把 $r$ 换成 $b-a+1$。在中央端点这一对数损失为 $o(I)$。这里删掉的是两整数的公共幂次；对于含高次幂的完整范数，商仍可能与父素数差具有同一底素数。对于平方自由核，去掉最大公因子后则确实互素。

### 每一条真实方向都有自己的大理想因子

令 $\mathfrak a_j=(A_j+B_j\sqrt2)$，使其绝对理想范数为 $|R_j|$。以下均取上面的晚区间，排除 2 和 5 已由约分证明保证。对于任意奇 $h\mid R_j$，$\mathfrak a_j$ 在 $h$ 上恰落在一个分裂素理想的支上；其指定的根是 $\sqrt2\equiv -A_j/B_j$。前面的斜率写为 $+A_j/B_j$，各自同时取负保持“两个根是否一致”的判别。若两条弦在一个分支上分别具有赋值 $v,w$，则 $h^{\min(v,w)}\mid D_{ij}$；每个有理素数最多有一个分支在两条本原弦之间重复。因此
$$
 \operatorname{Nm}\gcd(\mathfrak a_i,\mathfrak a_j)\mid |D_{ij}|.
$$
这里理想的最大公因子、最小公倍数按各素理想赋值取最小值、最大值。置
$$
 \mathfrak u_j=\mathfrak a_j/\gcd(\mathfrak a_j,\operatorname{lcm}_{i\ne j}\mathfrak a_i).
$$
$m=1$ 时空集的最小公倍数为单位理想。对每个素理想，至多一个下标的赋值严格大于其余下标的全部赋值，故 $\mathfrak u_j$ 两两互素；逐条有
$$
 \operatorname{Nm}\mathfrak u_j
  \ge \frac{|R_j|}{\prod_{i\ne j}|D_{ij}|}
  \ge \frac{|R_j|}{T^{m-1}}.                                         \tag{6}
$$
所以在 $q(b-a)+k=o(I)$、$m\log(2T)=o(I)$ 时，**每一条被选方向**都保有 $\log\operatorname{Nm}\mathfrak u_j=(1-o(1))I\log10$。该条件涉及所选方向的数目乘标签跨度。$I$ 稍大于跨度本身时，若 $m$ 随 $N$ 增长，仍须检查第二个条件。因 $|R_j|<\min_t\ell_t$（同端同高），这些理想同时避开所取端点所有原长行的私有有理素数。式 (6) 控制理想因子的总对数质量，允许该质量分布在许多素数或高次幂上。

对于任意短弦的两个实际父行 $a(j),b(j)$，有
$$
 z_{b(j)}-z_{a(j)}=\pm\mu_j(A_j+B_j\sqrt2)\equiv0\pmod{\mathfrak u_j}.
$$
不同弦的此式并不需要共用一个父行。**若所有弦共用锚点 $a$**，则在各自独立的模数上，所有右侧都等于同一个 $z_a$。换成实际平衡代表就是
$$
 \gamma_{b(j)}\equiv\eta^{m_a-m_{b(j)}}\gamma_a\pmod{\mathfrak u_j}.
$$
同一端点所有 $m_t$ 至多为两个相邻整数：$m_t=\lfloor\tfrac12\log_\eta(z_t/|e_t|)\rfloor$，而 $z_t$ 互相之比为 $1+O(10^{-q})$，$|e_t|$ 互相之比至多 10，小于 $\eta^2$。故修正指数只取 $-1,0,1$；若全星共用同一指数，多项同余无修正地匹配同一平衡素生成元。所得模数虽满足中国剩余定理，这些关系的来源始终是已存在的真实短弦。

**实际有理因子的分配。** 因每个奇有理素数只在两个分裂支上出现，最多两种 $\operatorname{Nm}\mathfrak u_j$ 含有它。对被两行共有的底素数，将它的全部幂指派给任意一方，另取一个相反的指派方案；只出现一次者在两个方案中都给原行。每个方案所得各行的有理因子两两互素。对任一 $j$，两方案给它的对数质量之和至少为 $\log\operatorname{Nm}\mathfrak u_j$，所以其中一个方案至少给它一半。于是存在**同一方案**及至少 $\lceil m/2\rceil$ 条弦，分别获得两两互素的正整数
$$
    n_j\mid |R_j|,\qquad
    n_j\ge(\operatorname{Nm}\mathfrak u_j)^{1/2}
       \ge |R_j|^{1/2}T^{-(m-1)/2}.
$$
这里因子可以是合数。在 (6) 的近全对数条件下，每个 $n_j\ge10^{(1/2-o(1))I}$。选取与各 $\mathfrak a_j$ 一致的根 $r_j\equiv -A_j/B_j\pmod {n_j}$（$B_j$ 可逆），普通整数中国剩余定理给**同一** $r_0\pmod {\prod_j n_j}$，使 $r_0^2\equiv2$ 且所有这些弦的分量都满足 $A_j+B_j r_0\equiv0\pmod {n_j}$。若 $m\to\infty$，在选出的弦中还可保留 $\gg m$ 条，使每条各带一个不同的实际分裂素数 $h_j\gg m\log m$：每个 $n_j>1$，各挑一个素因子，至多 $\pi(c m\log m)$ 个落在该阈值以下，取小绝对 $c$ 即可。这里的底素数可以在 $R_j$ 中出现偶数次。

### 完整乘积中的未配对素因子

在固定 $m$ 时还有额外的 $I\log10/2$。取每个弦的正向元 $\alpha_i=A_i+B_i\sqrt2$，其中 $A_i,B_i>0$。写
$$
 \prod_i\alpha_i=X_0+Y_0\sqrt2=D(x+y\sqrt2),\qquad D=\gcd(X_0,Y_0)>0.
$$
$x,y$ 是正的互素整数，$D$ 与 10 互素，$10^J\mid y$，因为各 $\alpha_i$ 模 $10^J$ 都是标量单位。令 $U=|x^2-2y^2|$。这里 $x+y\sqrt2\ge y$，再次用同一个 Ridout 乘积式可得，对每个固定 $\epsilon>0$，
$$
 U\gg_\epsilon 10^J\max(x,y)^{-\epsilon}.
$$
$\max(x,y)\le10^{(1+o(1))mI}$，故当 $m$ 固定时 $\log U\ge(1-o(1))I\log10$。

对每个奇 $h\mid\prod R_i$，在两个分裂素理想上分别记正向元乘积的总赋值为 $x_h,y_h$。每个本原 $\alpha_i$ 至多占一个分支，否则两个坐标均被 $h$ 整除，矛盾。去掉有理公因子 $D$ 恰好从两边各减去 $\min(x_h,y_h)$，故 $v_h(U)=|x_h-y_h|$。每支的总赋值减去该支的最大单项赋值，不超过该支所有两两最小赋值之和；这些最小赋值又全计入相应 $D_{ij}$，因为同一分裂素理想在所有公共层上的根一致。因此
$$
 \log L_0\ \ge\ \tfrac12\left(\sum_i\log |R_i|+\log U\right)
                    -\sum_{i<j}\log |D_{ij}|.                          \tag{5}
$$
对任意固定 $m\ge1$，可得 $\log L_0\ge((m+1)/2-o(1))I\log10$。特别是两条不平行的真实短弦满足 $\gcd(|R_1|,|R_2|)\le10^{(1/2+o(1))I}$。这一结论对共用锚点的弦和不共用锚点的弦均成立。式 (3)–(5) 只迫使实际范数的联合算术规模增长，仍允许许多父素数同时出现。

[Lean 核验](Formal/DecimalBlocks/PrimeWindowStarCharacters.lean)包括有号父范数差、残余因子在奇分裂素数处非零、赋值转移、去公因子后的同根行列式整除，分支层数、未配对及独占赋值、两个相反分配中至少半数弦保留一半权重，以及实际平衡指数的单位群转换。Ridout 与 Ungar 的应用见上文书面证明。
