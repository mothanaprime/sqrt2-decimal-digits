# 实代数数的齐次范数在晚时间块中的模圆弧占用

固定实代数无理数 $\alpha$，次数 $n\ge2$，取其本原整系数最小多项式 $f$。一条物理行有不同的十进时刻 $i<E$，令
\[
 Q=10^E-10^i,\quad p\in\mathbb Z,\quad (p,Q)=1,\quad
 e=p-\alpha Q,\qquad \frac1{10N}\le |e|<\frac1N,\qquad
 F=Q^n f(p/Q).
\]
$F$ 是非零整数；若 $f$ 首系数是 $a_n$，则 $F=a_n\operatorname{Nm}_{\mathbb Q(\alpha)/\mathbb Q}(p-\alpha Q)$。以下允许 $F$ 为合数。每个 $(i,E)$ 只计一次；在原项目的候选组中，同一合法滞后只属于一个标签，因为两种大素因子不能同时出现在 $qt$、$t<r<q$ 中。

**定理。** 采用 $N=10^k,\ H=\lfloor\sqrt N\rfloor$，固定 $C>0$。把行的起点和终点都限制在 $[I,I+CH]$，置 $X=10^{I+CH}$。固定 $0<\varepsilon<1$。沿 $k\to\infty$ 且 $I/H\to\infty$ 的一切序列，对所有充分晚的块和任意一个整数模数 $M$，若
\[
 M\le X^{n-1},\qquad M^2\ge X^{2n-3+\varepsilon},\qquad
 \Delta=\frac{M^2}{X^{n-1+\varepsilon}},
                                                                    \tag{1}
\]
则模 $M$ 圆上的每条长度至多 $\Delta$ 的弧，在整块内满足：

| 放入弧中的数 | 每弧最多物理行数 |
|---|---:|
| 任意次数的无号值 $|F|$ | $8$ |
| 任意次数的有号值 $F$ | $5$ |
| 二次时的无号值 $|F|$ | $5$ |

这里可以事后选择模数和弧，行计重，不要求各 $F$ 事先互异。同一结论当然包括较窄的范围 $M^2\ge X^{2n-3+2\varepsilon}$；(1) 的下界正好使 $\Delta\ge X^{n-2}$。二次时即 $\Delta\ge1$。模数在全块共用，所有候选组、起点、终点和两种误差符号同时计入。

## 一、一次主项与最近倍数的消元

置 $B=10^I$，对每行令 $x_j=Q_j/B\in\mathbb Z_{>0}$。有 $x_j\le10^{CH}=X^{o(1)}$、$B=X^{1-o(1)}$、$N=X^{o(1)}$。因为特征为零且 $f$ 不可约，$f'(\alpha)\ne0$。有一个固定实多项式 $g$ 使 $f(\alpha+t)=f'(\alpha)t+t^2g(t)$。在 $[-1,1]$ 上取 $|g|$ 的最大值，得逐行精确式及统一余项
\[
 F_j=f'(\alpha)Q_j^{n-1}e_j+
          Q_j^{n-2}e_j^2 g(e_j/Q_j),\qquad
 |F_j|\ll_f X^{n-1}/N .                                                \tag{2}
\]
对整数权重 $c_j$ 写 $T=\sum|c_j|$，$S_c=\sum c_jF_j$，并置
\[
 U_c=\sum c_j x_j^n,\qquad V_c=\sum c_j x_j^{n-1}p_j .
\]
于是
\[
 S_c=f'(\alpha) B^{n-1}(V_c-\alpha B U_c)
               +O_f(T X^{n-2}/N^2),\qquad |U_c|\le T10^{nCH}.           \tag{3}
\]

给任意固定 $\tau>0$、整数 $U\ne0,V$，Ridout 在 $2,5$ 两位给
\[
   |V-\alpha B U|\gg_{\alpha,\tau} B^{-\tau}|U|^{-1-\tau}.
\]
确实把 $V/(BU)$ 既约后记作 $v/q$，$q$ 的非 $2,5$ 部分至多 $|U|$。在 Ridout 的乘积不等式中，$\prod_{s=2,5}|vq|_s\le |U|/q$，所以乘回 $B|U|$ 后有 $|V-\alpha BU|\gg Bq^{-1-\tau}$，并且 $q\le B|U|$。有限例外和 $V=0$ 均可吸收于常数，因 $\alpha$ 无理且不为零。若 $U_c=0,V_c\ne0$，则在 (3) 中直接用 $|V_c|\ge1$。因此只要矩向量 $(U_c,V_c)$ 非零，
\[
   |S_c|+O_f(TX^{n-2}/N^2)
         \gg_{f,\tau} X^{n-1-\tau-o(1)}T^{-1-\tau}.                    \tag{4}
\]
式中左侧 $O_f$ 可统一换成正的固定常数乘该量。[Ridout，1958](https://www.cambridge.org/core/journals/mathematika/article/abs/padic-generalization-of-the-thuesiegelroth-theorem/184D2F54BF73AA6628E3066DE70172A3)

考虑总权重 $T=X^{o(1)}$ 且存在整数 $m_c$ 使 $|S_c-Mm_c|\le\Delta$ 的关系。下文实际只需两行之差，所以原始权重总和总可取 $2$；更一般的表述对任意统一的 $X^{o(1)}$ 预算成立。若矩向量非零，(4) 对所有固定 $\tau>0$ 给 $|S_c|\ge X^{n-1-o(1)}$；(2) 的余项仅为 $X^{n-2+o(1)}$。因 $\Delta\le X^{n-1-\varepsilon}$，这种关系的倍数商 $m_c$ 必非零。矩向量为零的关系已在任何候选矩直线上，无须对其倍数商作假设。两个商都为零时，两矩都只能是零，以下没有用零商相消。

所有这些关系的矩向量位于同一至多一维的有理线性子空间。否则选取两份矩向量独立的关系 $c,d$。由 (2) 有 $|m_c|,|m_d|\le X^{n-1+o(1)}/M$。取 $h=m_d c-m_c d$，其矩向量仍非零，同时
\[
 T_h=\sum|h_j|\le X^{n-1+o(1)}/M,\qquad
 |S_h|\le(|m_c|+|m_d|)\Delta\le M X^{-\varepsilon+o(1)} .
\]
由 $\Delta\ge X^{n-2}$，还有 $T_h X^{n-2}/N^2\le M X^{-\varepsilon+o(1)}$。而 (4) 对 $h$ 的下界至少为
\[
    M^{1+\tau}X^{-n\tau-o(1)}\ge M X^{-n\tau-o(1)} .
\]
取 $n\tau<\varepsilon$ 即矛盾。各 $o(1)$ 可沿每条反例序列理解，故以上统一覆盖事后选择的行、模数和圆弧。

## 二、一个模圆弧至多涉及两个起点和四个终点

取 $\sigma_j=1$ 来统计 $F_j$，取 $\sigma_j=\operatorname{sgn}F_j$ 来统计 $|F_j|$。弧内任两行给一份两项近关系 $\sigma_jF_j-\sigma_lF_l$。把两个矩乘回 $B^n,B^{n-1}$，得到
\[
 A=\sigma_j Q_j^n-\sigma_l Q_l^n,\qquad
 D=\sigma_j Q_j^{n-1}p_j-\sigma_l Q_l^{n-1}p_l .
\]
$A\ne0$，因为 $Q$ 的 $2$ 进赋值给出起点 $i$，继而 $10^E=Q+10^i$ 给出终点。于是若有任何近碰撞，所有近碰撞的 $D/A$ 为同一有理数 $\lambda$。特别地，同弧内所有行有同一个有理标记
\[
                   C_0=\sigma_j Q_j^{n-1}(p_j-\lambda Q_j).            \tag{5}
\]
没有任何近碰撞时结论直接成立。

若两来源指数不同，令 $a$ 为较早者。晚段 $I\ge1$ 保证 $Q$ 偶；由完全既约，$p$ 奇。因两项的 $2$ 进阶不同，
\[
                      v_2(A)=na,\qquad v_2(D)=(n-1)a .
\]
$A/D$ 的 $2$ 进阶就是 $a$。若有三个不同起点，就可从弧内取两对不同最早起点的行，不能具有相同的矩斜率。这证明至多两个起点，未用范数为素数。$i=0$ 不包含在此晚段中。

若 $C_0=0$，所有入弧完全既约分数都有 $p/Q=\lambda$，只能有一个分母、一个物理行。设 $C_0\ne0$。令 $d=n-1\ge1$，$a=N|\lambda-\alpha|$、$b=N|C_0|$，则对 $y=Q_j$ 有
\[
           1/10\le |N e_j|
             =|N(\lambda-\alpha)y+\sigma_j NC_0/y^d|<1 .
\]
以 $l,z$ 表示入弧分母的最小与最大值；$l=z$ 时已结束。令 $\widetilde b=b/l^{d-1}$。对每个 $y\ge l$ 有 $b/y^d\le\widetilde b/y$，在 $y=l$ 时相等。两端的三角不等式给 $az\le1+\widetilde b/z$、$\widetilde b/l\le1+al$，所以
\[
               a\le 1/(z-l),\qquad \widetilde b\le lz/(z-l).
\]
不同十进终点的 $Q$ 至少相差九倍。若有五个终点，就能取一个实际 $y$ 满足 $y\ge81l,\ z\ge81y$，于是
\[
  |Ne_j|\le ay+\widetilde b/y
     \le\frac{y/z+l/y}{1-l/z}
     \le\frac{2/81}{1-81^{-2}}<1/10 ,
\]
矛盾。至多四个终点，两起点合计至多八行。

## 三、有号值的五行界，以及二次时的无号值

若弧中有两起点 $A_1=10^{i_1}<A_2=10^{i_2}$ 与两终点 $S_1=10^{E_1}<S_2=10^{E_2}$ 形成完整四边矩形，则 $Q_{ab}=S_b-A_a$。其交替和为零。四个 $p$ 的对应交替和为整数，绝对值 $<4/N<1$，也恰为零。

有号模型中 $\sigma_j=1$。代入 $p_j=\lambda Q_j+C_0/Q_j^d$，可知函数
\[
       S\longmapsto (S-A_2)^{-d}-(S-A_1)^{-d}
\]
在 $S_1,S_2$ 处取相同值。但其导数为 $-d[(S-A_2)^{-d-1}-(S-A_1)^{-d-1}]<0$，矛盾。两起点、四终点的无四环图，至多一个终点可连两起点，故至多五条边。

无号模型 $n=2$ 时 $d=1$。每列的绝对倒数差取
\[
 A(S)=\frac{A_2-A_1}{(S-A_1)(S-A_2)}
 \quad\text{或}\quad B(S)=\frac1{S-A_1}+\frac1{S-A_2},
\]
取决于该列两范数号是否相同。两函数皆严格递减，且 $A(S)<B(S)$。只剩 $A(S_1)=B(S_2)$ 的可能，由 $A_1/A_2,A_2/S_1\le1/10$ 得 $162/100\le S_2 A_2/S_1^2\le200/81$，与此量为十的整数次幂矛盾。因此二次无号情形也无四环、至多五行。这一论证没有用 $\alpha=\sqrt2$，也没有用 $F$ 的素性。较高次数的无号结论取前面已证明的八行。[二次倒数差的有限证明](prime-window-collinear-differences.md)

**晚段与全表。** 例如只取起点 $I\ge H\log N$ 的长度 $H$ 的物理块，再合并右侧一个相邻块，可满足上述晚段假设且覆盖这些起点的全部行。早段对每个候选 $q$、每个标签最多有 $O(H\log N)$ 个起点，故组内平均的直接代价为 $O(H\log N)$。模数和弧可逐块重选；若每个晚块选 $J$ 条弧，跨全部候选组的晚行数至多 $O(JN/H)$。这些结论约束的是实际齐次范数在所选弧中的占用，尚未控制覆盖整张原表所需的弧数。

[Lean 证明](Formal/DecimalBlocks/PrimeWindowAlgebraicNormArcs.lean)验证了任意实系数多项式在根处的一阶展开、齐次化后的精确二阶余项，以及所有次数共同使用的倒数幂包络和五端点中间点排除。二次的混号四环数值矛盾及五边计数复用前一模块。Ridout 定理、矩空间的渐近消元和一般次数的微分单调性为纸面证明。
