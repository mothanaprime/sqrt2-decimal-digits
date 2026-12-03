# 定量子空间定理给出的晚起点与例外尺度

取实代数无理数 $\alpha$、整数底 $B\ge2$、常数 $A,\gamma>0$。称 $h\ge1$ 在时间 $Fh$ 前有一次命中，如果有整数 $0\le I\le Fh$、$1\le b<B^h$ 和 $u$ 满足
$$|u-(B^I+b)\alpha|\le A B^{-(1+\gamma)h}.$$
允许全部 $b$。记 $\mathcal D(F)$ 为含有至少一个这样的 $h$ 的二进尺度段下标，即 $[2^s,2^{s+1})\cap\mathbb N$ 中有命中的 $s\ge0$。

**定理。** 对一切 $F\ge2$，
$$\#\mathcal D(F)\ \ll_{\alpha,B,A,\gamma}\ F^2\log^2(2F). \tag{1}$$
文末还给出时间与额外精度同时变化的界，并分别注明已发表定理与预印本所给的强度。这里计数覆盖全部 $s$，上界与最大的检验尺度无关。原题可取 $B=10,\alpha=\sqrt2,A=27,\gamma=3$；一般 $n=3h,3h+1,3h+2$ 的目标半径均不超过这一个。作为直接推论，任给 $\varepsilon>0$，在自然密度一的 $s$ 上，对该尺度段的**每个** $h$、**所有**允许的 $b$，任一见证均有
$$ I>h\frac{\sqrt{\log h}}{(\log\log h)^{1+\varepsilon}}.\tag{2}$$
确实，对于 $s\le J$ 可以把所需的 $F$ 统一放大到 $O(\sqrt J/(\log J)^{1+\varepsilon})$，由 (1) 得违反 (2) 的 $s\le J$ 至多 $O(J/(\log J)^{2\varepsilon})$。在临界速率 $c h\sqrt{\log h}/\log\log h$，取固定的 $c>0$ 足够小，同理可使每个充分大的 $[J/2,J]$ 内至少一半的尺度段均没有这么早的见证。这里的密度指尺度段下标 $s$ 的自然密度。命中的存在性仍待证明。

## 把不同尺度放在同一族固定线性形式中

置 $X=B^I,\ z=(u,X,b)$。首先沿所有 $h\to\infty$ 的见证都有 $b/X\to0$、$u/X\to\alpha$。对 $\sqrt2$ 可直接用二次范数的 $\|q\sqrt2\|\gg1/q$。一般实代数无理数由 Roth 定理有 $\|q\alpha\|\gg_{\alpha,\eta}q^{-1-\eta}$；此式对未约分分母同样成立。选择 $\eta$ 小到 $(1+\gamma)/(1+\eta)>1$，代入 $q=X+b$，得 $X+b\gg B^{(1+c)h}$，其中 $c>0$。因此 $I>h$ 且上述两个极限成立。[Roth 原文](https://doi.org/10.1112/S0025579300000644)

取包含 $\alpha$ 的正规数域 $K\subset\mathbb C$。在 $K$ 的每个无穷处 $v$，选代表嵌入 $\sigma_v$，令 $a_v=\sigma_v^{-1}(\alpha)$。在坐标 $(Z_1,Z_2,Z_3)$ 取三行
$$(Z_1-a_v(Z_2+Z_3), Z_2,Z_3).$$
在每个有限处取三个原坐标行。这组形式完全固定，逐处行列式为 1；用归一化绝对值，若 $w_v=[K_v:\mathbb Q_p]/[K:\mathbb Q]$，在实、复嵌入下第一行均给出 $|u-\alpha(X+b)|^{w_v}$。

记 $\kappa=\min(\gamma,1)/4,\ \rho=1+\kappa$。按 $r=\rho^{-j}$ 把 $h/I$ 分在 $[r,\rho r)$，$0<r\le1$。在一个这样的箱中给三行指定原始指数：
$$
e_{\infty}=(-(1+2\kappa)r,\ 1,\ \rho r),\qquad
e_p=(0,-t_p,0),\quad t_p=v_p(B)\log_B p \quad(p\mid B).
$$
其余 $e_p=0$。对充分大的 $h$，每一局部行满足 $\|L_i^{(v)}(z)\|_v\le X^{w_v e_{p,i}}$。因 $\sum_{p\mid B}t_p=1$，所有原始指数之和为 $-\kappa r$。取 $\bar e_p=(\sum_i e_{p,i})/3$，按原文的规范置
$$c_{iv}=w_v(e_{p,i}-\bar e_p)/2,\quad Q=X^2,\quad \delta=\kappa r/6.$$
逐处之和为零，$\sum_v\max_i c_{iv}\le (5/4+\kappa r/3)/2<1$，$0<\delta\le1$。每个局部扭曲因子至多为 $X^{w_v\bar e_p}$。所以扭曲高度 $H_{\mathcal L,c,Q}(z)\le X^{-\kappa r/3}=Q^{-\delta}$。允许 $u,X,b$ 有公因子；该高度本就具有射影不变性。

## 高度区间如何控制全部早起点尺度

应用 Evertse–Ferretti 的**定理 2.3**。其假设 (2.4)–(2.10) 由上述局部形式和权重满足，行列式乘积 $\Delta_{\mathcal L}=1$。若 $z$ 不在该定理的真例外空间 $T(\mathcal L,c)$，全部可能的 $Q$ 落入
$$[1,C_0]\ \cup\ \bigcup_{d=1}^{m_0}[Q_d,Q_d^{\omega_0}],$$
其中 $\log C_0=O(1/\delta)$，$m_0\ll\delta^{-2}\log(2/\delta)$，$\omega_0\ll\delta^{-1}$；常数与 $r,F$ 无关。这里保留高度区间能把关于 $F$ 的幂降到 2。[Evertse–Ferretti，定理 2.3 与式 (2.22)–(2.25)](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf)

排除 $T$ 对所有 $r$ 是一致的。原文命题 17.5 及 (2.21) 后的说明表明 $T$ 定义在 $K$ 上，其高度上界只依赖固定的局部形式，因此只取有限多种值。每个真 $K$-子空间中的有理点都满足某条非零有理线性关系 $a u+dX+cb=0$；可对非零 $K$-系数方程按 $K/\mathbb Q$ 基取坐标。沿见证除以 $X$ 取极限，必有 $a\alpha+d=0$，由无理性得 $a=d=0$，又由 $b>0$ 得 $c=0$，矛盾。因此所有充分大 $h$ 的见证避开全部这些例外空间。[Evertse–Ferretti，命题 17.5](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf)

若 $Q\le C_0$，则 $h<\rho r I\ll r/\delta=O(1)$。在一个其余区间令 $I_d=\log Q_d/(2\log B)$。有
$$r I_d\le h<\rho r\omega_0 I_d.$$
这只覆盖 $O(1+\log \omega_0)=O(\log(2/r))$ 个二进尺度段。因此单箱最多贡献 $O(r^{-2}\log^2(2/r))$ 个尺度段。$I\le Fh$ 要求 $r>1/(\rho F)$。对这些几何递减的 $r$ 求和，得到 (1)。

[Lean 有限验证](Formal/DecimalBlocks/FixedHLateAdvance.lean)包含三行指数的逐处中心化、总预算、从局部界到对数扭曲高度，以及从有限个乘法区间统一计算所能接触的二进尺度段总数。双参数几何分箱中至多损失一因子 $O(G)$ 也有 Lean 证明。Roth 定理、Evertse–Ferretti 的高度区间及例外空间定理，以及最后的渐近密度推论使用书面证明。

## 二次无理数的双参数界

对固定的实二次无理数 $\alpha$，还可让精度增益随尺度变化。令 $F\ge2,\ G\ge1$，用时间 $I\le Fh$ 与半径 $A B^{-h-h/G}$ 定义 $\mathcal D(F,G)$。则
$$\boxed{\quad\#\mathcal D(F,G)\ll_{\alpha,B,A} F^2G^3\log^2(2FG).\quad} \tag{3}$$
常数同时独立于 $F$ 和 $G$。例如给定 $a,b_0\ge0$ 满足 $2a+3b_0<1$，则在自然密度一的二进尺度段中，每个充分大的 $h$ 都满足
$$\|(B^I+b)\alpha\|>A B^{-h-h/(\log h)^{b_0}}
  \qquad(0\le I\le h(\log h)^a,\ 1\le b<B^h).$$
对 $s\le J$ 按最大的 $F\asymp J^a$、$G\asymp J^{b_0}$ 放宽条件，(3) 给坏段数 $O(J^{2a+3b_0}\log^2(2J))=o(J)$。

证明中 $\kappa=1/(4G)$，选择 $h\ge C G$，其中 $C$ 只依赖 $\alpha,B,A$。二次无理数的 $\|q\alpha\|\ge c_\alpha/q$ 给
$$X+b\ge (c_\alpha/A) B^{h+h/G}.$$
所以 $b/X\ll_{\alpha,A}B^{-h/G}$ 且 $|u/X-\alpha|\ll_{\alpha,A} B^{-h/G}$。所有预定例外空间只取有限多种，与全部 $F,G$ 无关。对一条非零有理关系 $a'u+d'X+c'b=0$，若 $(a',d')\ne(0,0)$，用 $|a'\alpha+d'|>0$ 及这两个一致误差，增大 $C$ 就能排除；若 $(a',d')=(0,0)$，由 $b>0$ 直接排除。因此 $h\ge CG$ 可供所有参数共用。常数 $A$ 也可被 $B^{h/(2G)}$ 吸收，用同一门槛即可。

小高度区间仅允许 $h\ll r/\delta\ll G$。其余区间中 $m_0\ll (G/r)^2\log(2G/r)$、$\omega_0\ll G/r$。取箱比 $\rho=1+1/(4G)$，$r=\rho^{-j}>1/(\rho F)$。几何级数给 $\sum_j r^{-2}\ll F^2/(1-\rho^{-2})\ll GF^2$，这正是 (3) 相比固定精度多出的第三个 $G$ 因子。小尺度 $h\ll G$ 合计只占 $O(\log(2G))$ 个二进段。

### 任意代数次数也满足双参数界

式 (3) 对任意固定的实代数无理数均成立。以下补充独立于 $G$ 的处理；二次时上一段的一次范数估计更短。

先挑一个固定的整数 $D_0$，使 $b/X\le B^{-D_0}$、$|u/X-\alpha|\le(|\alpha|+1)B^{-D_0}$ 足以把 $z$ 排除在前述全部三维例外空间之外。只需对有限多条非零有理关系分别取界。若 $I\ge h+D_0$，两不等式对充分大 $h$ 自动成立（将 $D_0$ 增大一单位或给误差再留一个常数因子）。三维证明遂直接给 (3) 的预算。

若 $I<h+D_0$，设 $q=B^I+b$，则 $q\le C_1 B^h$。若 $d=[\mathbb Q(\alpha):\mathbb Q]\ge2$，整数最小多项式与中值定理给 $\|q\alpha\|\gg_\alpha q^{1-d}$，故 $h\asymp_{\alpha,B,A,D_0}\log q$，常数独立于 $G\ge1$。此处 $u$ 与 $q$ 无需既约。当 $h\ge C_2 G$ 且 $C_2$ 足够大时，
$$|u-\alpha q|\le A B^{-h-h/G}\le A C_1^{1+1/G}q^{-1-1/G}\le q^{-1-1/(2G)}.$$

现在对二元向量 $(u,q)$ 使用同一高度区间定理。在每个无穷处选 $(Z_1-a_v Z_2,Z_2)$，取原始指数 $(-(1+1/(2G)),1)$。有限处用原坐标、零指数。将各处的两个权重减去局部均值并除以二，包含局部次数归一化。取 $Q=q^2$，$\delta=1/(8G)$，则每处权重和为零、最大权重总和为 $(1+1/(4G))/2\le1$，扭曲高度至多 $q^{-1/(4G)}=Q^{-\delta}$。例外 $K$-直线仍只取固定有限多种。任一反复进入其中的有理向量有固定有理斜率，而 $u/q\to\alpha$；故充分大 $h$ 后无例外。小高度只允许 $h\ll G$。其余 $O(G^2\log(2G))$ 个区间各使 $\log q$ 落在比值 $O(G)$ 的区间中，$h\asymp\log q$ 将这一覆盖变为 $O(G^2\log^2(2G))$ 个二进尺度段。这项可吸收到式 (3)。此支只用了初等次数界和二维高度区间定理。

## 共用权重区间可将双参数界降为平方

采用 Stephan 于 2026 年 11 月发布的预印本定理 2.1，可对所有实代数无理数加强式 (3) 为
$$\#\mathcal D(F,G)\ll_{\alpha,B,A} (FG)^2\log^2(2FG). \tag{4}$$
在此输入下，时间 $I\le h(\log h)^a$ 与额外精度 $h/(\log h)^{b_0}$ 的密度一排除范围扩展为 $a+b_0<1/2$。式 (3) 只调用已发表的 Evertse–Ferretti 定理。[Stephan，预印本定理 2.1](https://arxiv.org/pdf/2611.16536)

保留原来的短起点 $I<h+D_0$ 分支。在其余见证上令 $r=h/I\in[1/F,1]$，直接取
$$e_\infty=(-(1+1/(2G))r,\,1,\,r),\qquad e_p=(0,-t_p,0)\quad(p\mid B).$$
当 $h\gg G$ 时所有原始界成立。逐处按原定义中心化并除以二。实处原始均值 $(1-r/(2G))/3\ge1/6$，每个中心化权重都有同一个上界 $5w_v/12$。有限处上界为 $w_v t_p/6$。所有上界之和 $\le7/12$，权重只在固定的无穷处与底数的素因子上方取非零值。定理中形式数参数 $R$ 可据固定支持大小一次放大。故满足其关于整套权重的额外假设。取 $Q=X^2$。中心化前所有原始指数的总和为 $-r/(2G)$（一般底数对所有有限处求和），扭曲高度至多 $Q^{-r/(12G)}\le Q^{-1/(12FG)}$。所有 $r$ 共用 $\delta=1/(12FG)$。有限例外空间的排除仍使用固定形式的高度界。

预印本给出同一组 $O((FG)^2\log(2FG))$ 个 $Q$ 区间。每个区间将 $I$ 限在 $[I_d,\omega I_d]$，$\omega\ll FG$；故相应 $h$ 全部位于 $[I_d/F,\omega I_d]$，只覆盖 $O(\log(2FG))$ 个二进段。小高度 $Q\le C_0$ 只需 $h\le I\ll FG$。二维分支仍由已发表的定理给 $O(G^2\log^2(2G))$，由此得到 (4)。
