# 所有尺度中重复的素理想与有相近素数的行

取原表的内点孤立行。尺度为 $N=10^k$，$H=\lfloor\sqrt N\rfloor$，$r=\lfloor N^{1/10}\rfloor$，素数 $H/(2r)<q\le H/r$。一行给出 $d=qt$，$1\le t<r$，$E=i+d<N$，$Q=10^E-10^i$，$p$ 为最近整数。记
\[
 e=p-\sqrt2 Q,\quad (10N)^{-1}\le|e|<N^{-1},\quad z=p+\sqrt2 Q,
 \quad F=p^2-2Q^2=\sigma\ell,
\]
其中 $\ell$ 为正素数，$\sigma=\pm1$。素数范数自动给出 $(p,Q)=1$。同一物理行只属于一个尺度，因误差带两端的开闭规定；同尺度内两个候选素数之积大于 $H$，故其组和标签也唯一。以下均取充分大尺度。

**主要结论。** 令 $X$ 为任意两条不同真实行中较大的范数。给定 $0<\varepsilon<1/4$，充分大的 $X$ 满足 $|a\ell-b\ell'|>X^{1-\varepsilon}$，同时允许 $1\le a,b\le X^{10^{-10}\varepsilon}$。这也使实际出现的每个充分大素数在所有尺度唯一决定其原行。完整证明见下文式 (5)–(8)。

## 一个素理想在所有表中至多出现一次

每个正素数 $\ell$ 在所有尺度、所有候选步长中总共至多出现两行。两行若都出现，分别生成 $\mathbb Z[\sqrt2]$ 中的两个共轭素理想。这里包括 $i=0$。已知 $\ell$ 而未给出尺度时，所有满足 $i\ge\lceil\log_2(C\log(3\ell))\rceil$ 的行合计至多一条，其中 $C$ 是绝对常数。

证明。由 $q\gg10^{2k/5}$ 和 $E\ge d\ge q$ 有 $k=O(\log E)$，且 $E<N$ 给出 $d\gg E^{2/5}$。均匀地有
\[
 z=2\sqrt2\,10^E(1+O(10^{-d})),\qquad \log_{10}\ell=E-k+O(1).       \tag{1}
\]
任意同素数的两行有相同的范数符号，因为 $3\mid Q$，而 $F\equiv1\pmod3$。若其生成相同理想，则 $z'/z=\eta^n$，$n\in\mathbb Z$，$\eta=3+2\sqrt2$。设 $E'\ge E$，$h=E'-E$。由 (1)，$h=O(\log E')$，因而 $E'\asymp E$，$h=O(\log E)$。若 $h>0$ 则 $n>0$，且 $T=10^h$ 满足
\[
 |\eta^n-T|\ll T10^{-\min(d,d')},\qquad
 |\eta^n-T|\ge (T+1)^{-1}.
\]
下界来自非零整数 $1+T^2-T\operatorname{Tr}(\eta^n)$，它模 $T$ 为 1，另一嵌入的绝对值至多 $T+1$。上界中的 $T\le E^{O(1)}$，而 $\min(d,d')\gg E^{2/5}$，矛盾。若 $h=0$，则 $\eta^n=1+o(1)$ 迫使 $n=0$，相同的 $z$ 给出相同的 $p,Q$。再用 $v_2(Q)=i$ 和 $Q/10^i+1=10^d$ 恢复同一行。正素数范数只容许两个理想，因此总数至多二。

为证最后一句，令 $a=\lceil\log_2(C\log(3\ell))\rceil$，在两行均有 $i\ge a$ 时使用公共模 $2^a$。写 $z=\eta^m\gamma$，$\sqrt\ell<\gamma<\eta\sqrt\ell$；(1) 给 $0\le m\ll\log(3\ell)$。另一理想的平衡代表为 $\sigma\eta\bar\gamma$，故若共轭理想也出现，两个实际指数必满足 $2^{a-1}\mid m+m'+1$。这里使用 $[\eta]$ 在模 $2^a$ 商去可逆有理标量后的阶为 $2^{a-1}$。取 $C$ 足够大即可排除。已知素数也可把两方向以及 $0\le m\ll\log(3\ell)$ 全部枚举，恢复分母后从误差直接读出尺度。[同尺度的公共模与单位阶](prime-window-own-orientation.md)

## 不同素数在各尺度之间的加权间距

固定 $0<\varepsilon<1/4$。存在 $C_\varepsilon$ 使下述判定同时适用于所有充分大高度 $X$。称 $E>C_\varepsilon H$ 的行为晚行。取任意两个不同晚行，只要求其素数均在 $[X,4X]$ 内。对所有整数 $1\le a,b\le X^{\varepsilon/16}$，有
\[
               |a\ell-b\ell'|>X^{1-\varepsilon}.                       \tag{2}
\]
两行的尺度、组和端点均可不同。证明也适用于原表的完全既约内点合数范数。同尺度同时间块的两行估计及其双消元已在[局部范数的最大公因数](local-norm-lcm.md)中得到。这里用实际范数的量级在所有尺度上确定共同的时间范围，并由此同时对任意第三个近邻计数。

令 $Y=\log_{10}X$。由 (1) 两个端点均为 $Y+O(\log Y)$，且若 $C_\varepsilon$ 足够大，两起点最小值 $I$ 与每个端点满足 $I\ge(1-\varepsilon/32)Y$、$E_j-I\le\varepsilon Y/16$。置 $M=10^I$、$u_j=Q_j/M$。取 $c_1=a\sigma_1,c_2=-b\sigma_2$，$U=\sum c_j u_j^2$，$V=\sum c_j u_jp_j$。则
\[
 a\ell-b\ell'=2\sqrt2 M(V-\sqrt2 M U)+\sum_jc_je_j^2,
 \quad |U|\le2X^{3\varepsilon/16},\quad \sum |c_je_j^2|\le2X^{\varepsilon/16}.
\]
当 $U\ne0$ 时，取 $\tau=\varepsilon/16$，Ridout 给出 $|V-\sqrt2 MU|\gg_\tau M^{-\tau}|U|^{-1-\tau}$。代入有严格余量，即得 (2)。若 $U=0$，则 $V\ne0$，否则两式消元给出 $u_2p_1=u_1p_2$，两个正既约分数及其分母相等，进而是同一物理行。此时主项绝对值至少 $2\sqrt2 M$，仍有 (2)。[Ridout 1958 年原文](https://doi.org/10.1112/S0025579300001339)

## 在每个尺度选一组，压低有近邻的行数

在任一有限组原行中，把**两条不同的行**连边，当它们的范数之比较大者至多是较小者的两倍，且令 $x=\min(\ell,\ell')$ 后存在各自任选的整数系数
\[
 1\le a,b\le x^{\varepsilon/64},\qquad |a\ell-b\ell'|\le x^{1-2\varepsilon}.     \tag{3}
\]
交换两个系数可见此关系对称。相同素数在不同行的重复也可算作近邻。有至少一个邻居的总行数至多为早行总数的两倍。

确实 (2) 禁止两晚邻接。若一早行的素数为 $P$，两个不同晚邻居的素数为 $x_1,x_2$，记 $X=\min(P,x_1,x_2)$。三者都在 $[X,4X]$。各自的证据写作 $|a_jx_j-b_jP|\le(4X)^{1-2\varepsilon}$。消去 $P$ 得
\[
 |a_1b_2x_1-a_2b_1x_2|\le 2(4X)^{1-2\varepsilon+\varepsilon/64}.
\]
左右两个系数至多 $(4X)^{\varepsilon/32}<X^{\varepsilon/16}$，右端小于 $X^{1-\varepsilon}$，与 (2) 矛盾。故每个早行至多承担一个晚邻居。每个有邻居的晚行任选一个实际早邻居即可单射计数。这一步允许查看完整表之后选择不同系数。

选取从固定充分大的初始尺度至 $K$ 的所有原行。对固定尺度及标签的早行，起点 $i<C_\varepsilon H$；任两起点相距至少 $k$，因为若相差 $1\le j<k$，$10^j e$ 仍在最近整数的区间内，其绝对值已经至少为 $1/N$。故每标签的早行至多 $1+C_\varepsilon H/k$。候选素数数目 $\asymp H/(rk)$ 来自素数定理，求和得
\[
 \#\{\text{截止 }K\text{ 有近邻的行}\}
 \ll_\varepsilon\sum_{k\le K}\frac{H_k}{k}\left(1+\frac{H_k}{k}\right)
 \ll_\varepsilon\frac{10^K}{K^2}.                                      \tag{4}
\]
在尺度 $K$ 的候选素数和标签上取平均，某个 $q$ 上，拥有**同尺度或任意较早尺度的任意组**中 (3) 近邻的行，其组平均为 $O_\varepsilon(H_K/K)$。此前有限个初始尺度只含有限多个固定范数，对充分大 $K$ 无影响。原表中的范数可彼此远离，因而这个有邻子类仍不能覆盖全部原行。

## 全部起点的同步分离定理

固定 $0<\varepsilon<1/4$，取 $\kappa=10^{-10}\varepsilon$。存在 $X_0(\varepsilon)$，使任意 $X\ge X_0$、任意两条不同的真实行及任意整数 $1\le a,b\le X^\kappa$ 都有
\[
 \ell,\ell'\in[X,4X]\qquad\Longrightarrow\qquad |a\ell-b\ell'|>X^{1-\varepsilon}.       \tag{5}
\]
两行可以来自所有尺度和组。特别地，每个充分大的素数在全部实际表中至多出现一条；每条实际素数与全表中大小可比的每个其他实际素数之间都留有 (5) 的空隙。证明也适用于所有完全既约的合数内点范数。这覆盖前面充账所留下的早行。

**稀疏分母引理。** 固定 $0<\theta<1$、实代数无理数 $\alpha$ 与 $s\le4$。对于充分大 $X$，给定非零整数 $w=\sum_{j=1}^s c_j10^{n_j}$，其中 $0\le n_j$，$10^{n_j}\le X^2$，$|c_j|\le X^{\theta/16}$，则每个整数 $P$ 满足 $|P-\alpha w|> X^{-\theta}$。

这是[有限个十进幂频率引理](pell-modular-counts.md)的固定指数版本。设有无穷多个反例，$X\to\infty$；置 $y_j=c_j10^{n_j}$，去掉总是为零的坐标。在含有无穷多反例的有理线性子空间中取维数最小的 $V\subseteq\mathbb Q^{s+1}$，保留其内的反例。在 $V^*$ 中从各 $y_j$ 选极大无关子集，视维数需要再加 $P$ 取得一组有理坐标。所有原 $y_j$ 都仅依赖所选 $y$ 坐标。各新点为整数向量，高度 $\le X^3$（固定常数由 $X$ 大时吸收），有界高度反例只可能有限，因为线性式非零。实位的形式 $L=P-\alpha\sum y_j$ 在 $V$ 上非零；若 $P$ 已选，则用 $L$ 替换 $P$，其 $P$ 系数为 1，否则替换一个在 $L$ 中系数非零的 $y$。其余实位形式保持为坐标，2、5 两处均取全部坐标。因此各处分别线性无关。每个保留在实位的 $y_j$ 贡献 $|y_j|\,|y_j|_2|y_j|_5\le|c_j|$，被替换的整数坐标只留下两个至多为 1 的有限位因子。总乘积至多 $X^{-\theta+s\theta/16}\le X^{-3\theta/4}$，小于高度的一个固定负幂。把所选整数坐标同时除以其公因子 $g$，总乘积乘上 $(g|g|_2|g|_5)^{-\dim V}\le1$，而高度减小，故也满足本原版本的假设。有界本原方向若出现无穷多次，原线性式是同一非零定值的整数倍，亦不可能。对于维数至少 2，子空间定理把解限制在有限多个真有理子空间，和 $V$ 的最小性矛盾。维数 1 时 $L$ 为非零整数坐标的非零常数倍，可直接排除。若 $w=0$，同样精度只能有 $P=0$。以下就用这一合并表述。[Schlickewei 的多处子空间定理](https://www.numdam.org/item/CM_1992__82_3_245_0/)

**有理缩放后的二次恒等式。** 写 $Y=\log_{10}X$。由 (1)，两行都满足 $E=Y+O(\log Y)$，所以 $|E-E'|=O(\log Y)$，$X\ll z,z'\le X^{1+o(1)}$，$|\bar z|,|\bar z'|\le1$。为吸收两种范数符号，取整数 $\lambda=b\sigma',\mu=a\sigma$，则 $D=\lambda F'-\mu F=b\ell'-a\ell$。反设 $|D|\le X^{1-\varepsilon}$。给定正整数 $A,B$，置
\[
 \beta=Bz'-Az,\quad W=\lambda A z'-\mu B z,\quad S=\lambda A^2-\mu B^2.
\]
记 $\mathcal N$ 为二次域范数。逐项展开即得
\[
 \mathcal N(W)-\lambda\mu\mathcal N(\beta)=S D,
 \qquad BW=Sz+\lambda A\beta.                                         \tag{6}
\]
符号任意，尤其 $S$ 可负。当 $S=0$ 时还有
\[
 B^2 D=\lambda\big[Bz'\bar\beta+A\bar z\beta\big].                    \tag{7}
\]
这三式均在整数环内清分母后使用。

下面给出统一的数值条件。假设某个固定 $0<\delta\le\varepsilon$ 满足 $\kappa\le\delta/1000$，并能选 $1\le A,B\le X^{\delta/1000}$ 及 $|\beta|\le X^{1-\delta}$。有 $|\bar\beta|\le 2X^{\delta/1000}$。若 $S\ne0$，由 $|S|\ge1$ 和 $|\lambda A\beta|\le X^{1-\delta+2\delta/1000}=o(X)$ 得 $|W|\gg |S|X/B$。由 (6) 得
\[
 |\bar W|\ll X^{-\delta+4\delta/1000}+X^{-\varepsilon+\delta/1000}
          <X^{-\delta/2}.
\]
此处第一项来自 $B|\lambda\mu|\,|\mathcal N(\beta)|/(|S|X)$。$W=P+w\sqrt2$ 的整数系数 $w=\lambda A Q'-\mu BQ$ 为四个十进制幂的和，系数至多 $X^{2\delta/1000}$，各幂至多 $X^2$。对 $\theta=\delta/2$ 应用稀疏分母引理，因为 $2\delta/1000<\theta/16$。它强制 $P=w=0$，与刚得的 $|W|\gg |S|X/B$ 矛盾。若 $S=0$，(7) 给
\[
 |\bar\beta|\le \frac{B|D|}{|\lambda|z'}+
                  \frac{A|\bar z|\,|\beta|}{Bz'}<X^{-\delta/2}.
\]
对 $w=BQ'-AQ$ 用同一稀疏引理，强制 $Bz'=Az$。两既约分数相等，故为同一物理行，矛盾。

**三种滞后及固定常数的选择。** 依次取
\[
 \delta_0=\varepsilon/100,\qquad \delta_1=\delta_0/10000,
 \qquad \kappa=\delta_1/10000.
\]

1. 若 $\max(d,d')\le\delta_0Y$，则 $I=\min(i,i')\ge(1-\varepsilon/32)Y$ 且 $E_j-I\le\varepsilon Y/16$。前面 (2) 的 Ridout 证明只用了这两个不等式，直接适用。
2. 若 $\min(d,d')\ge\delta_1Y$，取 $A/B=10^{E'-E}$，将正负整数指数写成正整数的比。于是 $A,B=Y^{O(1)}$，$B10^{E'}=A10^E$，而 $|\beta|\le O(B10^{i'}+A10^i+A+B)\le X^{1-\delta_1+o(1)}$。取 $\delta=\delta_1/2$，满足上节全部数值条件。
3. 剩余情形可令第一行的 $d<\delta_1Y$，第二行的 $d'>\delta_0Y$。取 $A/B=10^{E'}/Q=10^{E'-E+d}/(10^d-1)$，负指数移入分母。于是 $A,B\le10^{d+|E'-E|}\le X^{\delta_1+o(1)}$，并且**精确有** $AQ=B10^{E'}$。由 $z=2\sqrt2 Q+e$，得 $|\beta|\le 2\sqrt2 B10^{i'}+A+B\le X^{1-\delta_0+\delta_1+o(1)}$。取 $\delta=\delta_0/2$，因 $\delta_1<\delta/1000$，再次满足全部条件。三种情形穷尽全部原行，(5) 得证。

由 (5)，在比较全体过去及未来尺度时，取 $1\le a,b\le x^{\kappa}$，$x=\min(\ell,\ell')$ 且 $\max(\ell,\ell')\le 4x$。满足 $|a\ell-b\ell'|\le x^{1-\varepsilon}$ 的不同原行在充分大高度根本没有。因此，同一个素数不能以任何理想方向或单位指数在不同的行中重复出现。比较对象是与实际范数同量级的少量整数倍；仍可能有许多相距很大的不同素数进入同一候选组。

**去掉高度比假设。** 仍用同一个 $\kappa=10^{-10}\varepsilon$。令 $X=\max(\ell,\ell')$；对充分大的 $X$ 和所有不同真实行，均有
\[
  1\le a,b\le X^\kappa \quad\Longrightarrow\quad |a\ell-b\ell'|>X^{1-\varepsilon}.   \tag{8}
\]
若此式失效，则较小范数至少为 $(X-X^{1-\varepsilon})/X^\kappa\ge X^{1-\kappa}/2$。仍令 $Y=\log_{10}X$，由 (1)，充分大时 $|E'-E|\le 2\kappa Y$、两端均在 $[(1-2\kappa)Y,(1+o(1))Y]$，且 $z,z'\gg X^{1-2\kappa}$。在第一种滞后中，$I\ge(1-2\kappa-\delta_0)Y$、$E_j-I\le(2\kappa+\delta_0+o(1))Y$，满足原有 Ridout 条件。在第二种滞后中 $A,B\le X^{2\kappa}$，$|\beta|\le X^{1-\delta_1+2\kappa+o(1)}$。在第三种中 $A,B\le X^{\delta_1+2\kappa}$，$|\beta|\le X^{1-\delta_0+\delta_1+2\kappa+o(1)}$。这两种选择仍分别满足 $A,B\le X^{\delta/1000}$ 和 $|\beta|\le X^{1-\delta}$。在 (6)、(7) 的除法中，将 $X$ 换成 $X^{1-2\kappa}$ 最多使两个共轭上界乘上 $X^{2\kappa}$。有 $2\kappa\le\delta/1000$，故上界依旧小于 $X^{-\delta/2}$。这样 (8) 同时覆盖范数相差超过常数倍的行。

[Lean 的消元、单射计数、单位迹非零与平移范数恒等式](Formal/DecimalBlocks/PrimeWindowCrossScalePrimes.lean)。此文件的有限引理与已有的 [Ridout 二行展开](Formal/DecimalBlocks/LocalNormSeparation.lean) 合用；外部的 Ridout 定理、素数定理和上文的统一渐近推导为书面证明。
