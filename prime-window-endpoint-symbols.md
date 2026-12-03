# 同一端点的素数范数与二次剩余符号

固定 $N=10^k$、$r=\lfloor N^{1/10}\rfloor$，固定候选素数 $q\asymp N^{2/5}$，记 $G=10^q-1$。一个右端点 $E<N$ 的不同标签 $d_a=qt_a$，$1\le t_a<r$，给出 $i_a=E-d_a$、$Q_a=10^{i_a}(10^{d_a}-1)$。保留实际内点行
$$
 e_a=p_a-\sqrt2 Q_a,\qquad 1/(10N)\le |e_a|<1/N,\qquad
 F_a=p_a^2-2Q_a^2=\sigma_a\ell_a,\quad \ell_a\text{ 为有理素数}.
$$
素性给出 $(p_a,Q_a)=1$。删去 $i_a<\lceil k/2\rceil+1$ 的行，充分大 $k$ 时每个标签至多删一行，其余行的有理素数范数在全表两两不同。此后 $4\mid Q_a$，$p_a$ 为奇数，$F_a\equiv1\pmod8$，因而 $\ell_a\equiv1,7\pmod8$ 分别对应正、负范数。[全表素数唯一性与前缀损失](unit-window-lifts.md)

## 两处私有素理想的交叉符号

取 $z_a=p_a+Q_a\sqrt2$，$\mathfrak l_a=(z_a)$，$\eta=3+2\sqrt2$。对任意整数 $m_a$ 置 $\gamma_a=z_a\eta^{-m_a}$，其中允许选择原来的平衡指数。在 $\mathbf F_{\ell_a}$ 中，$\mathfrak l_a$ 所选的根是 $-p_a/Q_a$。令 $\chi_a(w)$ 为 $w\bmod\mathfrak l_a$ 的二次剩余符号。由于 $\eta=(1+\sqrt2)^2$，$\chi_a(\gamma_b)=\chi_a(z_b)$。对于每个奇素数 $h\ne\ell_a$，有
$$
 \left(\frac{h}{\ell_a}\right)=\left(\frac{F_a}{h}\right).
 \tag{1}
$$
这是有理二次互反律以及 $F_a\equiv1\pmod4$ 的直接应用。特别地，$Q_a$ 的每个正因子在该私有模都是平方，因为对 $h\mid Q_a$ 有 $F_a\equiv p_a^2\not\equiv0\pmod h$，而 $(2/\ell_a)=1$。[Mathlib 中的二次互反律](https://leanprover-community.github.io/mathlib4_docs/Mathlib/NumberTheory/LegendreSymbol/QuadraticReciprocity.html)

对不同的两行定义有号行列式及其共轭表达式
$$
 \Delta_{ab}=p_bQ_a-p_aQ_b,\qquad S_{ab}=p_bQ_a+p_aQ_b.
$$
有
$$
 \Delta_{ab} S_{ab}=F_bQ_a^2-F_aQ_b^2.
 \tag{2}
$$
模 $\ell_a$ 右端非零，因为 $\ell_a\ne\ell_b$ 且 $(Q_a,\ell_a)=1$。对 $\ell_b$ 也成立。因此 $\Delta_{ab}$ 与 $S_{ab}$ 均非零，两者均与 $\ell_a\ell_b$ 互素。这还给出适用于所有起点的退化判别。若另考察两个范数为同一奇素数 $\ell$ 的行，在同一根处 $\Delta_{ab}\equiv0$、$S_{ab}\not\equiv0\pmod\ell$，在共轭根处则 $S_{ab}\equiv0$、$\Delta_{ab}\not\equiv0\pmod\ell$。下文的二元矩阵只在私有有理素数互异时使用。

**共同因子的符号。** 对每个 $h\mid |\Delta_{ab}|S_{ab}$ 的素数，
$$
 (h/\ell_a)=(h/\ell_b).
 \tag{3}
$$
$h=2$ 时两者均为一。对于奇 $h$，若 $h\mid Q_a$，由 $h\mid\Delta_{ab}$ 或 $h\mid S_{ab}$ 及 $(p_a,Q_a)=1$ 得 $h\mid Q_b$，两符号均为一。其余情形两个 $Q$ 都可逆，$p_a/Q_a\equiv\pm p_b/Q_b\pmod h$，于是 $F_a/Q_a^2\equiv F_b/Q_b^2\pmod h$。由 (1) 即得 (3)。特别是这些奇素数都在 $\mathbf Q(\sqrt{F_aF_b})$ 中分裂，(2) 已排除分歧素数。$2$ 也分裂，因为 $F_aF_b\equiv1\pmod8$。

公因子在私有域是平方，所以可以从行列式中约掉。具体写成
$$
 f_{ab}=(Q_a,Q_b)=10^{E-\max(d_a,d_b)}(10^{(d_a,d_b)}-1),\qquad
 D_{ab}=\Delta_{ab}/f_{ab}.
$$
互素性给出 $(D_{ab},(Q_a/f_{ab})(Q_b/f_{ab}))=1$。代入 $p_a=\sqrt2 Q_a+e_a$ 得到
$$
 0<|D_{ab}|<\frac{Q_a+Q_b}{N f_{ab}}
 \ll\frac{10^{\max(d_a,d_b)-(d_a,d_b)}}{N}.
$$
同端不同标签的 $i_a,i_b$ 不同，约去 $f_{ab}$ 后两个分母恰有一个偶数，故 $D_{ab}$、$S_{ab}/f_{ab}$ 都为奇数。还有一个可直接作有限检验的证明。置 $u=Q_a/f_{ab},v=Q_b/f_{ab}$。由 (2) 对 $h\mid|D_{ab}|$ 有 $F_av^2\equiv F_bu^2\pmod h$ 且 $(h,uv)=1$。将 (1) 延拓到任意正奇数 $h$ 的 Jacobi 符号，立刻得到 $(h/\ell_a)=(h/\ell_b)$，可以直接代入整个 $|D_{ab}|$。对 $h\mid S_{ab}/f_{ab}$ 同样有效。

把 $z_b$ 和其共轭分别代入私有根，得到
$$
 \chi_a(\gamma_b)=(D_{ab}/\ell_a),\qquad
 \chi_a(\bar\gamma_b)=(S_{ab}/\ell_a)=(S_{ab}/\ell_b)=\chi_b(\bar\gamma_a).
 \tag{4}
$$
若 $p_a/Q_a<p_b/Q_b$，则 $D_{ab}>0$。由 (3)，$(D_{ab}/\ell_a)=(D_{ab}/\ell_b)$。反向的行列式为 $-D_{ab}$，故 $\chi_a(\gamma_b)\chi_b(\gamma_a)=(-1/\ell_b)=\sigma_b$。若两范数异号，斜率较大者一定大于 $\sqrt2$，对应正范数。于是得到与排序无关的结论
$$
 \chi_a(\gamma_b)\chi_b(\gamma_a)=-1
 \quad\Longleftrightarrow\quad \sigma_a=\sigma_b=-1.
 \tag{5}
$$
单位指数 $m_a$、$m_b$ 的大小及其剩余类完全自由。(4) 的两个式子分别对应选定的素理想和共轭生成元，将两者交换会改变 (5)。

## 不假设短归返时的计数与秩下界

在固定 $(q,E)$ 的所有剩余负范数行上，从 $a$ 向 $b$ 画一条箭头当且仅当 $\chi_a(\gamma_b)=-1$。(5) 保证每一对顶点间恰有一个方向。每条箭头都证明 $\gamma_b\bmod\mathfrak l_a\notin\langle G,\eta,2,3,5\rangle$，因为 $2,3,5,G$ 是 $Q_a$ 的正因子，而 $\eta$ 是平方。这对任意大的私有阶仍成立。

* 固定非负整数 $T$。若同一端点有 $w$ 条行各自至多具有 $T$ 个向外的非平方见证，即使只保留这些行也有 $w(w-1)/2\le wT$。故 $w\le2T+1$。求和所有 $E<N$，再除以 $r-1$，得到对**每个** $q$ 的真实子类组平均
  $$
    P_q^-(\text{向外见证}\le T)\le 1+\frac{N(2T+1)}{r-1}.
    \tag{6}
  $$
  $T=\lfloor N^{1/10-\delta}\rfloor$，$0<\delta\le1/10$ 时是 $O(N^{1-\delta})$。见证均在去前缀后的同端负行里计算；若计入更多真实见证，满足此上限的行只会更少。
* 若保留的负行总数为 $M=\sum_E v_E$，全表具有恰好 $\sum_E\binom{v_E}{2}\ge M^2/(2N)-M/2$ 条同端有向非平方见证。由 (6) 的计数证明，$N(2T+1)\le M/2$ 时至少半数保留行各自具有超过 $T$ 个见证。
* 在 $v$ 条负行上以 $B_{ab}\in\mathbf F_2$ 记录是否为非平方，任意填充对角。则 $B+B^\mathsf{T}=I+J$，其中 $J$ 是全一矩阵。由 $I=B+B^\mathsf{T}+J$ 得 $v\le2\operatorname{rank} B+1$。对任意秩至多 $s$ 的候选矩阵 $L$，把两方向至少一个错误的无序对连成无向图。任一独立集大小至多 $2s+1$，因为该主子矩阵上可把 $B$ 的对角选成 $L$ 的对角。因此至少有
  $$
   \frac12\left(\frac{v^2}{2s+1}-v\right)
  $$
  个错误无序对。证明此图论界，只需随机排列顶点，保留每个比其所有邻点靠前的顶点，独立集期望大小为 $\sum_a(1+\deg a)^{-1}\ge v^2/(v+2|\mathcal E|)$。对于至多牵涉 $T$ 个错误无序对的行，其诱导子图最大度至多 $T$，贪心取独立集给每端点最多 $(2s+1)(T+1)$ 条这种行。该结论允许每个 $(q,E)$ 的秩 $s$ 模型分别选取。正范数行间的矩阵在非对角处对称，(5) 不给正行数的同样上界。

秩条件有一个直接的乘法解释。在每个 $(q,E)$ 可自选 $s$ 个代数数 $u_1,\ldots,u_s$，要求它们在所考察的每个私有域都是单位。若某个负行子集中，每个 $b$ 能找到自己的指数向量 $e_b\in\mathbf F_2^s$，使
$$
 \gamma_b\prod_{h=1}^s u_h^{-e_{b,h}}
 \quad\text{在所有其他所选行 }a\text{ 的私有域同时为平方},
$$
则该子集至多 $2s+1$ 条。因为预测矩阵可分解为 $v\times s$ 的元素平方符号矩阵乘 $s\times v$ 的指数矩阵。指数允许依 $b$ 变化，同一列面对不同私有域时使用同一向量。任意整数次的 $\eta$ 或 $G,2,3,5$ 均可自由乘入，不增加 $s$。每个端点允许自行择取能达到的最大子集并择模板，组平均仍至多 $1+N(2s+1)/(r-1)$。这给出了无需预选任何短返回、也允许私有阶随范数增长的一类真实行的上界。

## 正范数的单位阶二进部分

写 $\epsilon=1+\sqrt2$，$\eta=\epsilon^2$。在晚行 $p_a>Q_a$、$4\mid Q_a$ 时，$p_a-Q_a$ 是正奇数，与 $F_a$ 互素。由 (1) 的乘法延拓到 Jacobi 符号以及 $F_a\equiv-Q_a^2\pmod{p_a-Q_a}$，得到
$$
 \chi_a(\epsilon)
 =\left(\frac{Q_a-p_a}{\ell_a}\right)
 =\sigma_a\left(\frac{F_a}{p_a-Q_a}\right)
 =\sigma_a(-1)^{(p_a-1)/2}.
$$
若 $F_a>0$ 且 $p_a\equiv3\pmod4$，$\epsilon$ 是非平方，故
$$
 v_2(\operatorname{ord}_{\mathfrak l_a}(\eta^{m_a}))
 =\max\{0,v_2(\ell_a-1)-1-v_2(m_a)\}
 \quad(m_a\ne0).
$$
这是有限域乘法群循环性的直接结果。$m_a=0$ 时阶为一。若 $F_a>0$ 且 $p_a\equiv1\pmod4$，$\eta$ 是四次幂。对负范数 $\ell_a\equiv7\pmod8$，全部平方都已是四次幂。

## 公共导子与真正大私有阶容许哪些定向？

固定整数 $C,N,B\ge1$，再固定任意有限锦标赛（每对顶点恰定一个方向）。存在 $z_a=p_a+Q_a\sqrt2$，具有以下各项性质：

1. $p_a,Q_a>0$，$z_a\equiv1\pmod{4C\mathbf Z[\sqrt2]}$，负范数 $F_a=-\ell_a$ 的有理素数 $\ell_a$ 两两不同；
2. $1/(10N)<|p_a-\sqrt2Q_a|<1/N$；
3. 按 $\sqrt{\ell_a}\le\gamma_a=z_a\eta^{-m_a}<\eta\sqrt{\ell_a}$ 唯一平衡后，$\eta^{m_a}\bmod\mathfrak l_a$ 的阶严格大于 $B$；
4. 私有交叉符号 $\chi_a(\gamma_b)$ 逐边给出指定锦标赛。

**证明。** 按顶点依次构造。上一步的各 $\mathfrak l_a$ 都与 $4C$ 互素，因为 $z_a\equiv1\pmod {4C}$。在每个已选私有域选择一个非零剩余类，使其平方符号给出从该旧顶点指向新顶点的指定结果。用中国剩余定理拼合这些类及模 $4C$ 的类 $1$，得到模 $\mathfrak m=(4C)\prod_a\mathfrak l_a$ 的可逆剩余类 $c$。选充分大的 $m$ 为 $\eta\bmod\mathfrak m$ 的阶的倍数，置 $L=\eta^m/(2N)$。在两个实嵌入中找素元 $\gamma\equiv c\pmod{\mathfrak m}$ 落进矩形
$$
    1.1L<\gamma<1.2L,\qquad 0.9L<-\bar\gamma<L.
$$
固定本归纳步的 $\mathfrak m$，Mitsui 素元定理给出 $\gg_{\mathfrak m}L^2/\log L$ 个素元。每个理想在该窄矩形中最多有一个生成元，两坐标之比已经处在上述平衡区间。剩余度二的有理底素数至多 $O(L)$，故可保留范数绝对值为真正有理素数的素元。另删去除 $\prod_{1\le b\le B}|\operatorname{Nm}(\eta^{mb}-1)|$ 的素数。该非零整数的对数为 $O(m B^2)$，每个候选有理底素数的对数为 $2m\log\eta-O_N(1)$，所以只损失 $O(B^2)$ 个不同底素数，每个底素数至多贡献两种私有素理想。前面已经选过的有限个底素数同样可删。[Kai，定理 1.2.1 的固定模数 Mitsui 素元定理](https://arxiv.org/pdf/2209.11816#page=2)

令 $z=\gamma\eta^m$。其共轭的绝对值在 $(0.45/N,0.5/N)$，新素数满足所需阶下界。CRT 保证了从旧顶点出发的边，反向边由 (5) 唯一决定。这里 (1)–(5) 中用未约分的 $\Delta,S$ 所作证明只需 $4\mid Q_a$、本原性与互异素数范数，直接适用于这些新元。可任取 $C$ 为有限个期望公共模数的公倍数。该构造逐点增大高度，$Q_a$ 的数值和端点都没有按 $10^E-10^{E-d_a}$ 指定。因此公共整除、实际近整数误差带和任意固定私有阶下界共同施加后，锦标赛仍可以任意指定；利用特定端点的进一步限制必须包含其他信息。

## 同一真实端点保留首尾各 $c\sqrt N$ 位的素数模型

还有一个对原表尺度一致的结论。存在绝对常数 $c>0$ 和 $C_0>0$，使充分大 $N=10^k$ 时，对**每个** $E\in[N/3,2N/3]$ 的整数端点、每个候选 $q$ 与其每个标签 $d=qt$，置
$$
 Q_*=10^E-10^{E-d},\qquad L=\lfloor c\sqrt N\rfloor,\qquad X=10^E/N.
$$
指定正负号 $\sigma$ 后，至少有 $X\exp(-C_0\sqrt N)$ 个**不同有理素数** $\ell$，各自对应整数 $p,Q>0$ 满足以下条件：

* $Q$ 与 $Q_*$ 的十进制前 $L$ 位、后 $L$ 位分别完全相同，$G=10^q-1\mid Q$，且 $p\equiv1\pmod {4\cdot10^L G}$；
* $1/(4N)<\sigma(p-\sqrt2Q)<1/(2N)$，$p^2-2Q^2=\sigma\ell$；
* 在由 $(p+\sqrt2Q)$ 指定的私有素理想处，实际平衡指数满足 $\operatorname{ord}(\eta^m)>X^{1/3}$。

在 $d\le c\sqrt N$ 的所有标签上，还可对应以整个 $10^d-1$ 代替 $G$。因为 $q\le H/r$，这至少覆盖每组中 $1\le t\le\lfloor cr\rfloor$ 的标签（必要时缩小 $c$）。可同时为固定端点或全表各标签分别选取不同的素数与不同的分母，因为待选择的位置数关于 $N$ 只有多项式增长，每个固定 $Q$ 在误差带内至多有一个 $p$。

**证明。** 令 $D=G$，在上述短标签上也可令 $D=10^d-1$。令 $f=4\cdot 10^L D$，$W=10^{E-L}$。取 $Q$ 的开区间 $(\lfloor Q_*/W\rfloor W,(\lfloor Q_*/W\rfloor+1)W)$，它的每个整数都和 $Q_*$ 有相同的前 $L$ 位。充分大 $N$ 有 $E-d>L+1$，所以 $Q_*$ 的后 $L$ 位均为零。施加 $z=p+Q\sqrt2\equiv1\pmod {f\mathbf Z[\sqrt2]}$ 同时保证尾数、$D\mid Q$、及 $p$ 的指定剩余类。再令 $e=p-Q\sqrt2$ 的有号值 $\sigma e\in(1/(4N),1/(2N))$。在 $(z,e)$ 平面，因 $z=2\sqrt2Q+e$，得到一个面积 $\asymp X10^{-L}$ 的开平行四边形，内部 $z\asymp10^E$、$|e|\asymp1/N$，绝对范数 $|ze|\asymp X$。

选整数 $M=\lfloor\log_\eta\sqrt{N10^E}\rfloor$，令 $w=z\eta^{-M}$。两个实坐标的变换行列式为一，得到包含在坐标绝对值 $O(\sqrt X)$ 范围内的凸集，中心的两个坐标绝对值均 $\asymp\sqrt X$。同余条件变为 $w\equiv\eta^{-M}\pmod {f\mathbf Z[\sqrt2]}$，这是一个可逆类。数域固定，模理想范数为 $f^2$，$\log f\ll L+\log D+1$；$D=G$ 时 $\log D\ll N^{2/5}=o(\sqrt N)$，短标签时 $\log D\ll c\sqrt N$。Kai 的定理 3.1.1 因此适用，误差为 $O(X\exp(-a\sqrt N))$，其中 $a>0$ 与 $E,q,t$ 无关。[Kai，含潜在例外零点的 Mitsui 定理](https://arxiv.org/pdf/2209.11816#page=10)

若存在例外实零点 $\beta$，主项中被积函数为 $1-\psi(\cdot)|\operatorname{Nm}(\cdot)|^{\beta-1}$。由于 $|\operatorname{Nm}(\cdot)|\asymp X$，其值至少 $\gg\min(1,(1-\beta)\log X)$。Stark 的有效界给出 $1-\beta\gg(2f)^{-A}$，某个绝对 $A$ 即足够。具体地，原始二次 Hecke 特征对应 $K=\mathbf Q(\sqrt2)$ 的至多二次扩张，其有限导子范数至多 $f^2$，故该扩张对 $\mathbf Q$ 的判别式 $\le |\Delta_K|^2 f^2$，次数至多四；套固定次数的 Stark 界即可。平凡特征的底域固定，同样无碍。再用 $\varphi_K(f)\le f^2$，加权主项下界为 $X\exp(-O(L+\log D+1))$。先选充分小的绝对 $c$，再增大 $N$，可使其超过上述误差两倍。因此素元数至少 $X\exp(-O(\sqrt N))$，已吸收除去权重 $\log X$ 的损失。[Thorner–Zaman 对 Stark 界的表述，公式 (1-4) 与定理 3.3](https://par.nsf.gov/servlets/purl/10104902)

每个素理想在该凸集内至多有 $O(1)$ 个生成元，因为两个嵌入的符号固定且第一坐标只变动常数倍。度二底素数有 $O(\sqrt X)$ 个，可删除。剩余素元的实际平衡指数为 $m=M+j$，因 $w$ 的两个坐标均 $\asymp\sqrt X$，故 $|j|\le C_1$，其中 $C_1$ 为绝对常数。取 $B=\lfloor X^{1/3}\rfloor$。若某个候选的私有阶至多 $B$，则其底素数整除
$$
   \prod_{|j|\le C_1}\ \prod_{1\le b\le B}
       |\operatorname{Nm}(\eta^{(M+j)b}-1)|.
$$
充分大 $N$ 时各因子非零，乘积对数 $O(MB^2)$。每个候选底素数对数 $\asymp\log X\asymp M$，故只需再删 $O(B^2)=O(X^{2/3})$ 个有理素数。每个分裂素数最多对应两个素理想，结论成立。这里的分母 $Q$ 可在首尾位条件内变动，不能把这些素数计作唯一规定分母 $Q_*$ 的真实行。此证明也未指定不同模型素数之间的锦标赛。

**给定真实行时，可以锁定它的精确平衡指数。** 仍在相同中央端点范围，设真实内点素数行的数据为 $p_*,Q_*,\sigma,e_*,\ell_*,m_*$。有 $X\exp(-O(\sqrt N))$ 个不同有理素数的模型可同时满足
$$
 \begin{gathered}
   m=m_*,\qquad z\equiv z_*\pmod {f\mathcal O_K},
   \qquad \gamma\equiv\gamma_*\pmod {f\mathcal O_K},\\
   |e-e_*|\ll 10^{-L}/N,\qquad
   |\ell/\ell_*-1|\ll 10^{-L},
   \qquad \operatorname{ord}_{(z)}(\eta^{m_*})>X^{1/3}.
 \end{gathered}
$$
这次保留原内点误差带 $1/(10N)\le|e|<1/N$ 及其符号。与上一结论一样，$Q$ 的前后各 $L$ 位完全匹配，$D\mid Q$。同余条件给出 $p\equiv p_*\pmod f$，因 $f\mid Q_*$ 与 $(p_*,Q_*)=1$，这是可逆类。

细证取 $h=N|e|$。固定 $Q$ 时，$m$ 为 $\lfloor\frac12\log_\eta(z/|e|)\rfloor$；在 $[1/10,1]$ 上指数改变之处是
$$
 b_j(Q)=\frac{2\sqrt2\,NQ}{\eta^{2j}-\sigma}.
$$
在这个区间近旁 $j\asymp N$，相邻切点的比值趋于 $\eta^2>10$。每个靠近端点 $10^{-u}$ 的切点（$u=0,1$）都满足 $|b_j(Q_*)-10^{-u}|\gg N^{-A}$，其中 $A$ 绝对。事实上
$$
 2j\log\eta-\log(2\sqrt2)-(E+k+u)\log10\ne0
$$
由两边代数数取范数可见，Matveev 给其绝对值 $\gg N^{-A}$。以真实 $Q_*=10^E(1-10^{-d})$ 和 $\eta^{2j}-\sigma$ 代替主项在对数上的改动 $O(10^{-d}+\eta^{-2j})$，小于上述下界。故真实 $m_*$ 在 $[1/10,1]$ 内的允许区间长度 $\gg N^{-A}$，即使 $h_*=N|e_*|$ 恰在一个切点也成立。[Matveev 的对数线性形式下界](https://www.mathnet.ru/eng/im314)

设 $v=10^{-L}$。对前缀区间内的 $Q$ 有 $|Q/Q_*-1|\ll v$，因而其中所有相关 $b_j(Q)$ 的变化量一致为 $O(v)$。在真实 $m_*$ 的允许区间内，于 $h_*$ 的 $O(v)$ 邻域中择取一个宽 $v$ 的子段，向内留出比上述变化量大的固定倍数 $v$。这总能做到，因为 $N^{-A}/v\to\infty$。此 $h$ 子段和所有前缀区间的 $Q$ 的笛卡尔积均保持 $m_*$、误差符号和内点带。在 Mitsui 证明中改用该积确定的平行四边形，面积 $\asymp Xv^2$，并改取剩余类 $w\equiv z_*\eta^{-M}\pmod f$。充分缩小同一绝对常数 $c$ 后，第二个因子 $v$ 仍被主项与误差间的余量吸收。又因 $h_*,h\ge1/10$，有 $|e/e_*-1|\ll v$，结合 $z/z_*=1+O(v)$ 即得素数范数的相对精度。这里 $\operatorname{ord}_{(z)}$ 仍在各模型自身的私有素理想处计算。

**公共剩余类也可同时取大阶。** 取任意固定 $0<\varepsilon<2/5$。对于每个 $q$，除至多 $N^{1-\varepsilon+o(1)}$ 个中央端点外，上述所有模型的公共投影类 $[\gamma]\bmod G$ 还有阶大于 $K=N^{2/5-\varepsilon}$。事实上 $R_q=\operatorname{ord}([\eta]\bmod G)\gg q$，而 $[\gamma]=[\eta]^{-m}$ 的阶为 $R_q/(R_q,m)$。若该数为 $u\le K$，则 $u\mid R_q$ 且 $m$ 为 $R_q/u$ 的正倍数。$m\le C_2N$，而 $M=\lfloor\tfrac12\log_\eta(N10^E)\rfloor$ 每个值至多有 $O(1)$ 个原像，$m=M+O(1)$。所以全部坏端点至多 $O(NK\tau(R_q)/R_q)$；$R_q>C_2NK$ 时为空，其余用 $\tau(R_q)=N^{o(1)}$。被排除的是端点，故对同一 $q$ 其余各端点在所有标签、所有模型与两个范数号上同时通过。[公共返回次数与群阶的推导](unit-window-common-return.md)

(6) 控制的是同端跨标签非平方见证少的行。对于其余负行，(5) 与矩阵秩给出必要结构，整组真实素数行的幂次上界仍待证明。相关文献中 Friedlander、Iwaniec、Mazur、Rubin 研究一个理想与其伽罗瓦共轭给出的 spin 以及素理想平均，此处比较两个不同私有素理想，以上计数只用有理二次互反律和有限图论。[Friedlander–Iwaniec–Mazur–Rubin, The spin of prime ideals](https://arxiv.org/abs/1110.6331)

Lean 模块检验了 (2)、两个私有根代入公式、有号范数的 Jacobi 互反、约分后行列式符号相等与换向的符号因子、整数出度计数，任意对角填充的 $\mathbf F_2$ 矩阵秩下界、乘法模板数量界，以及邻近给定误差的稳定子区间。Mitsui、Stark 和 Matveev 的应用是带原始出处的书面证明。[Lean 模块](Formal/DecimalBlocks/PrimeWindowEndpointSymbols.lean)
