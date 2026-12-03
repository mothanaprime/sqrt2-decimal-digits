# 任意固定段数的 Pell 范数剩余类

在[三段定理](prime-window-three-packets.md)的相同记号下，令 $m\ge1$ 为固定整数，$0<\tau\le1$ 固定。若 $\log_{10}A\le\sqrt q$，则存在 $\eta=\eta(m,\tau)>0$，使每个候选素数 $q$、每个 $d=qt$ 的实际行中，具有下式的行合计 $O_{m,\tau}(Nq^{-\eta})$ 条：

$$V_i F_i\equiv \sum_{j=1}^m c_{ij}10^{v_{ij}}\pmod{M_i},\quad
|c_{ij}|\le A,\quad 1\le V_i\le N^{2-\tau},\quad M_i\mid 10^q-1,\quad (10^q-1)/M_i\le 10^{q/10}.\tag{1}$$

下文的稀疏 Vandermonde 插值还将分母门槛提高到 $V_i<(N+1)^2/B_m$，其中 $B_m$ 是只依赖 $m$ 的显式整数。这时可统一取 $\eta=1/[60m(6m+4)^{2m+2}]$。

因此任意固定段数的整数表示（$V_i=1$）允许每行自由选择全部相位，仍有幂次节省。这个定理包括任意符号、各行不同的模数和分母，保留真实分母 $Q_i=10^i(10^d-1)$、误差界 $|P_i-\sqrt2 Q_i|<1/N$ 和 $(P_i,Q_i)=1$。组平均为 $O_{m,\tau}(N^{1-2\eta/5})$。三段专记另有更强的显式指数和较宽的分母门槛。此处的计数依然只涵盖满足 (1) 的实际行。

## 从近邻获得自身的有限相位平方根

以下固定 $d$，略去 $i=0$。在符合 (1) 的行里，如果一行距离任何其他行都大于 $W_0=\lfloor q^{1/4}\rfloor$，删去它；删去的行两两相距大于 $W_0$，共 $O(1+N/W_0)$ 条。其余每一行任选一个距离至多 $W_0$ 的原近邻。写 $\sigma=\tau/(20m)$、$K=\lfloor q^\sigma\rfloor$，同时逼近这一对行全部至多 $2m$ 个相位，得 $1\le D\le K^{2m}$、$0\le a\le D$ 及 $|v-aq/D|\le q/(KD)$，其中 $v\in[0,q)$。记号
$$X_D(v,a)=10^{v-aq/D}$$
取正实值，属于 $\mathbb Q(10^{1/D})$，其全部共轭同模。上下指标分别记 $i<j$，$T=10^{j-i}$、$h=P_j-TP_i$。真实分母的比例给 $(h,10)=1$、$|h|<(T+1)/N$，特别地 $h\ne0$，所有起点两两至少相隔 $k$。

各行的 $Y_i=\sum (c_{il}/V_i)X_D(v_{il},a_{il})$ 非零。在此域有根 $u_i^2=Y_i$、$u_j^2=Y_j$、$u_j=h+Tu_i$。这是三段专记中的整数结式提升：多项式 $R_i$ 改为至多 $m$ 项，取 $U=\lceil q/(KD)\rceil+D+1$，其结式对数界为
$$2D^2+D(4U+4W_0+2\log_{10}A+O_m(k))<q/2,$$
因 $D\le q^{\tau/10}$。公模仍至少 $G10^{-q/5}$，清分母和 $Y_i\ne0$ 的论证沿用该专记。域内公式
$$u_i=(Y_j-T^2Y_i-h^2)/(2Th),\qquad u_j=h+Tu_i$$
有一个好处。对于这两根，各自的非零幂基坐标都来自两行至多 $2m$ 个原始指标以及常数。每行保留来自自己的近邻对的一种根，即得到
$$u_i=\sum_{a\in S_i} r_{ia}X_D(v_{ia},a),\qquad r_{ia}\in\mathbb Q,\qquad |S_i|\le 2m+1.\tag{2}$$
在这里各 $a\bmod D$ 不重复，非零指标选两行中给出该指标的一个原始相位，常数指标直接取 $(v,a)=(0,0)$。这是因为模 $D$ 指标相同的任意两项的比为有理数。首次所选 $D$ 和相位表均可逐行不同。

## 有理坐标的共同分母

写 $B=\lceil q/K\rceil+2$。每个所用 $X=X_D(v,a)$ 满足 $10^BX$ 和 $10^B/X$ 都是代数整数（它们的 $D$ 次幂是整数）。记 $E(V)=\prod_p p^{\lceil\nu_p(V)/2\rceil}$，有 $V\mid E(V)^2$。由 $V_i10^B u_i^2$ 的整性得 $E(V_i)10^B u_i$ 整。由于 $(D,q)=1$，不同基指标之商的迹为零（各嵌入求和时出现一个完整的单位根和），因而
$$D r_{ia}=\operatorname{Tr}(u_i/X_D(v_{ia},a)),\qquad
D E(V_i)10^{2B}r_{ia}\in\mathbb Z.$$
且 $|r_{ia}|\le10^B\sqrt{m A 10^B}$，因为各嵌入下 $|Y_i|\le m A10^B$。上述迹与整性的基本事实亦见 [Stacks Project 的迹与范数](https://stacks.math.columbia.edu/tag/0BIE)及[整元的迹](https://stacks.math.columbia.edu/tag/032L)。

令 $b_i$ 是 (2) 全部有理系数的既约分母取最小公倍数后与 10 互素的部分。则
$$ b_i^2\mid D^3 V_i.\tag{3}$$
对 $p\mid D$、$p\nmid 10$，刚给的迹分母界得 $2\nu_p(b_i)\le 2\nu_p(D)+2\lceil\nu_p(V_i)/2\rceil\le3\nu_p(D)+\nu_p(V_i)$。对 $p\nmid10D$，令 $\alpha=10^{1/D}$，取局部自由环 $R=\mathbb Z_{(p)}[\alpha]$。每一个 $X_D(v,a)$ 都是 $\alpha^{-aq\bmod D}$ 乘一个 $p$ 进单位有理数，故任意不同基指标的系数不相消。若 $z=\nu_p(b_i)>0$，则 $p^z u_i\in R$ 且其模 $p$ 像非零。商环是 $\mathbb F_p[Z]/(Z^D-10)$，因多项式与其导数互素而为域的直积，所以这个非零像的平方仍非零。由 $V_i u_i^2\in R$，若 $2z>\nu_p(V_i)$ 则 $p^{2z}u_i^2\in pR$，矛盾。故 $2z\le\nu_p(V_i)$，得 (3)。特别地，因 $D^3\le N^{3\tau/10}$，有 $b_i\le N^{1-7\tau/20}<N$。[可分多项式的商环](https://stacks.math.columbia.edu/tag/05DS)

## 稀疏 Vandermonde 插值给出固定比例的分母门槛

更强地，定义只依赖段数的显式整数
$$ B_m=\prod_{\substack{p\text{ prime},\ p\nmid10\\p-1\le4m}}p^{\lfloor4m/(p-1)\rfloor}.$$
则 (3) 可加强为 $b_i^2\mid B_m V_i$（与 (3) 各自独立有效）。从而整篇定理可以统一取 $\sigma=1/(20m)$，并将 (1) 中的分母范围扩大到
$$1\le V_i<(N+1)^2/B_m.$$
对任一固定 $\tau>0$，这个范围在充分大尺度包含 $V_i\le N^{2-\tau}$。

证明。固定 $p\nmid10$，在 $\overline{\mathbb Q}_p$ 中取 $\nu(p)=1$。取 $D$ 次本原单位根 $\zeta$，对 (2) 的指标写 $\lambda_a=\zeta^{-aq}$，它们因 $(D,q)=1$ 而两两不同。记 $s_i=|S_i|\le 2m+1$，$W_a=r_{ia}X_D(v_{ia},a)$。把 $10^{1/D}$ 送到 $\zeta^j10^{1/D}$ 的各嵌入得到 $y_j=\sum_a W_a\lambda_a^j$；使用 $0\le j<s_i$ 即可。每个 $y_j^2$ 是 $Y_i$ 的一个共轭。所有 $X_D$ 在 $p$ 处均为单位，所以 $\nu(y_j)\ge-\nu_p(V_i)/2$。

给定 $a$，令 $P_a(Z)=\prod_{b\ne a}(Z-\lambda_b)=\sum_{j=0}^{s_i-1}d_jZ^j$，全部 $d_j$ 在 $p$ 处整。交换有限求和得
$$W_a\prod_{b\ne a}(\lambda_a-\lambda_b)=\sum_{j=0}^{s_i-1}d_jy_j.$$
任两个不同单位根之差满足 $0\le\nu(\lambda_a-\lambda_b)\le1/(p-1)$。为验证上界，写 $\xi=\lambda_a/\lambda_b$。若 $\nu(1-\xi)>0$，则 $\xi$ 的阶必是 $p^e$：其去掉 $p$ 幂的部分仍模极大理想为 1，而一个阶 $n$ 与 $p$ 互素的非平凡单位根不可能如此，因为其几何级数模极大理想为 $n\ne0$。在阶 $p^e$ 的情形，每个 $p\nmid t$ 的 $1-\xi^t$ 与 $1-\xi$ 有相同赋值。利用 $\Phi_{p^e}(1)=p$ 及全部本原共轭的乘积便得 $\nu(1-\xi)=1/\varphi(p^e)\le1/(p-1)$。

综上，$\nu_p(r_{ia})=\nu(W_a)\ge-\nu_p(V_i)/2-(s_i-1)/(p-1)$。各有理系数赋值是整数，于是
$$2\nu_p(b_i)\le \nu_p(V_i)+\left\lfloor\frac{2(s_i-1)}{p-1}\right\rfloor\le \nu_p(V_i)+\left\lfloor\frac{4m}{p-1}\right\rfloor.$$
这就给出了 $b_i^2\mid B_m V_i$。在新门槛下 $b_i^2<(N+1)^2$，故 $b_i\le N$。按定义 $(b_i,10)=1$；因 $N=10^k$、$k\ge1$，$b_i=N$ 不可能，故仍有 $b_i\le N-1$。后文的时间块与估计随后逐项适用。这里的显式 $B_m$ 是本证明的充分因子，其锐值未知。

## 同时逼近一对根，并搬运精确的平方恒等式

取 $L=6m+2$、$s=2m+1$，定 $\beta_{s+1}=\sigma/3$，递推 $\beta_j=\beta_{j+1}/(L+2)$，写 $J_j=q^{\beta_j}$。每行 (2) 的至多 $s$ 个相位，其到 $q\mathbb Z$ 的距离在 $s+1$ 个两两不交的区间
$$(q/J_{j+1},q/J_j],\qquad 0\le j\le s,$$
中必漏过一个。每行选一个漏过的 $j$，只按此 $j$ 分组。以下写 $J=J_j$、$J_+=J_{j+1}=J^{L+2}$。定义该行的有理数
$$a_i=\sum_{\operatorname{dist}(v,q\mathbb Z)\le q/J_+} r_{ia}10^{v-wq},\qquad |v-wq|=\operatorname{dist}(v,q\mathbb Z),\quad w\in\{0,1\}.\tag{4}$$
对该组使用跨度 $w_*=\lfloor q/(10^4(3J)^L)\rfloor$ 的时间块。每个块内每一对行，重新同时逼近两行在 (1)、(2) 中用到的全部相位（至多 $L$ 个），网格边数取 $\lceil2J\rceil$，得 $D'\le(3J)^L$ 及每项的 $|v-a'q/D'|\le q/(2JD')$。代入 $X_{D'}(v,a')$ 后的两个 $Y'$ 仍由该对的实际差值 $h$ 连接其平方根。与第一次相同，此次结式对数界中 $D',w_*,U'=\lceil q/(2JD')\rceil+D'+1$ 满足 $2(D')^2+D'(4U'+4w_*+2\log A+O_m(k))<q/2$。这里只在原目标 (1) 上做结式消元。

同样替换 (2) 中每一个 $X_D(v,a)$，保持各有理系数，所得 $u'$ 满足 $(u')^2=Y'$。证明这一点时，把 $u^2-Y$ 的展开项写成 $c_\ell10^{e_\ell-m_\ell q/D}$，这里 $e_\ell$ 是一个或两个相位之和，$m_\ell$ 是对应的一或两个旧指标之和。按 $m_\ell\bmod D$ 分组。每个纤维的原项和为零，因不同基幂线性独立。在纤维内选一项 $0$，令 $m_\ell-m_0=n_\ell D$。第一次的误差给 $|e_\ell-e_0-n_\ell q|\le4B$。在新指标 $m'_\ell$ 下则
$$|(m'_\ell-m'_0-D'n_\ell)q/D'|\le 2q/(JD')+4B<q/D'.$$
最后严格不等式由 $D'B/q=o(1)$ 保证，因为 $J^L=o(K)$。括号中的整数因此为零。整个旧纤维在新域的每项实值都乘了同一个因子，它的精确相消被保留；即使若干纤维落进同一个新指标也无妨。

现在对新域的根关系取幂基常数坐标。近圈的相位有 $D'|v-wq|/q\le (3J)^L/J_+=o(1)$，于是逼近指标只能是 $wD'$。远圈相位距 $q\mathbb Z$ 大于 $q/J$，其逼近指标必异于 $0,D'$。因此新根的常数坐标恰是 (4)，与这一对选的 $D'$ 无关。域里的平方根只有正负两种，于是每对行给出
$$\pm a_j-T(\pm a_i)=h.\tag{5}$$

## 时间块中的计数

同组每块里 $a_i=0$ 的行至多一条，否则 (5) 强迫 $h=0$。由 (3)、(4)，$a_i$ 的分母在 $2,5$ 之外整除 $b_i<N$。由迹的整数界及 $|v-wq|\le q/J_+$，存在只依赖 $m$ 的常数 $C_m$，使
$$ |a_i|\le 10^{S_0},\qquad\text{其分母的 }2,5\text{ 部分整除 }10^{S_0},\qquad
S_0=\lceil C_m(B+q/J_++\log_{10}(2A)+k+1)\rceil .$$
例如全部系数有同一分母 $D E(V_i)10^{2B}$，故取和时这部分无需为各项相乘。若三个非零投影行 $i<j<l$ 的两段间距都大于 $4S_0+10k$，用 (5) 的前一对清掉 $a_i$ 分母的 $2,5$ 部分，得到 $b_i a_j\in\mathbb Z\setminus\{0\}$。后一对则给
$$b_i |a_j|\le (N-1)(1+1/T_2)/N+N10^{S_0}/T_2<1,\qquad T_2=10^{l-j}.$$
矛盾，故每块除至多一条零投影行外，可由两个跨度 $4S_0+10k$ 的区间覆盖，所含行数为 $O_m(1+S_0/k)$。该组总数为
$$O_m\big((1+NJ^L/q)(1+S_0/k)\big).$$
由于 $J^L/J_+=J^{-2}$、$J^L/K=O(q^{-\beta_0})$、$J^L/\sqrt q=O(q^{-\beta_0})$，对有限个组求和，再加最初删除的近邻孤点，得到定理，可取 $\eta=\beta_0$。这一显式指数随 $m$ 增长很快趋零。

[Lean 模块](Formal/DecimalBlocks/PrimeWindowManyPackets.lean)检验按频率纤维搬运相消及对应的实指数和、用正交的迹抽取归一化坐标、从连续 Vandermonde 矩抽取单个系数、十进分母严格小于 $N$、约化环中非零元平方、迹分母在坏素数处的指数及整数指标的误差消去。两行的四次开方和有理投影复用[三段](Formal/DecimalBlocks/PrimeWindowThreePackets.lean)及[两段](Formal/DecimalBlocks/PrimeWindowTwoPackets.lean)模块。完整的数域选择、本次幂基的迹正交和总计数为上文的书面证明。
