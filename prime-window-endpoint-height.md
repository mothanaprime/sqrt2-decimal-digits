# 同一右端上平衡 Pell 单位的共同分式表示

设 $N=10^k$、$H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$、$H/(2r)<q\le H/r$ 为素数。真实完全既约孤立内点行的右端为 $E=i+qt$，分母为 $Q=10^E-10^i$，$z=p+Q\sqrt2$，$1/(10N)\le |p-\sqrt2Q|<1/N$，$\ell=|\operatorname{Nm} z|$ 为素数。私有素理想是 $\mathfrak l=(z)$。取 $\eta=3+2\sqrt2$、$\gamma=z\eta^{-m}$，其中 $\sqrt\ell\le \gamma<\eta\sqrt\ell$。

固定右端 $E$，置 $S=10^E$、$P=\lfloor\sqrt2 S\rfloor$、$W=P+S\sqrt2$。同一右端可以有至多两个实际指数。先固定其中一个 $m$，写 $U=\eta^m=u+v\sqrt2$。其两个实嵌入分别为 $U,U^{-1}$，$U\asymp\sqrt{SN}$、$\ell\asymp S/N$、$m\ll N$。对整数向量 $(a,b,c,d)\ne0$，高度记为 $B=\max(|a|,|b|,|c|,|d|)$；要在一行上表示该单位，要求
$$
                    aW+b=U(cW+d)\pmod{\mathfrak l}.                  \tag{1}
$$
即使允许两侧同为零，下述上界与排除仍成立。通常的一次分式另要求 $cW+d$ 在私有域非零。$W$ 是同端所有行共用的实际十进制前缀元素。[原始指数窗口](unit-window-agreement.md) · [各私有域中 $W$ 的精确有理坐标](prime-window-endpoint-sieve.md)

**公因子改变三条行的共同表示代价。** 设晚端点 $E>8H+Ck$ 的三条真实行共用同一个 $m$，素数范数互异。存在同一个行列式非零、在三处均有定义的一次分式，在这三个私有域中表示 $U$，系数高度至多
$$
              B_{\rm priv}\le C_0(S/N)^{3/4}.
$$
同一预算内，任何分式至多通过三个不同私有素数。再要求同一四元组模本组的 $G=10^q-1$ 也满足完整等式 (1)，三处同时通过就迫使关系在 $\mathbb Q(\sqrt2)$ 中成立，且
$$
              B_{\rm pub+priv}\gg S/\sqrt U\asymp S^{3/4}N^{-1/4}.
$$
因此同一个三元组的两种高度预算至少差 $\gg\sqrt N$ 倍。在私有插值的预算下，每个接受公共检验的四元组至多再覆盖两条原行。公共检验在这里指 $D=aW+b-U(cW+d)$ 的**两个整数坐标都为 $G$ 的倍数**。原行的 $G\mid Q$ 自动成立；一个事后选出的低高度分式满足这个额外检验，仍是单独的条件。

**每组的行数。** 允许看完数据后在每个 $(q,E,m)$ 选一个分式。上述私有插值预算再加公共检验后，每个 $q$ 捕获的组平均为 $O(N^{9/10})$。在更高的预算 $B\le\sqrt{SU}\,N^{-\epsilon}$，即使只要求私有检验，每个 $q$ 的组平均也至多
$$
          O_\epsilon\big(N^{9/10}+N^{1-2\epsilon+o(1)}\big). \tag{2}
$$
其中 $\epsilon>0$ 固定。取 $\epsilon=1/20$ 就有 $N^{9/10+o(1)}$。若每个 $(q,E,m)$ 最多选 $L$ 份，第一项乘以 $L$。这两项估计的覆盖范围均由所选分式决定。原表的无条件问题还需控制没有共同低高度表示的不同素数。

**自然高度可统一达到。** 每尺度只需舍去 $O((\log N)^2)$ 个候选 $q$，每个允许的 $(E,m)$ 便有一份与 $q$ 无关的共同分式，在整个公共环及所有私有域中都能作除法，且系数高度至多 $C\sqrt{SU/g}$。证明将所有同 $g$ 端点的分母范数归为同一个整数。[共享范数、完整定理与实算](prime-window-unit-denominators.md)

## 不同实际素数的范数乘积

令 $D=aW+b-U(cW+d)\in\mathbb Z[\sqrt2]$。在两个嵌入下 $W\asymp S$、$|\bar W|\le1$，从而
$$
                       |\operatorname{Nm}D|\ll S U B^2.              \tag{3}
$$
若 $s$ 个不同范数的行都满足 (1) 而 $D\ne0$，则对应的有理素数乘积整除这个非零范数，故 $(c_0 S/N)^s\le C S U B^2$（绝对常数 $c_0,C>0$）。取 $s=3$ 即得三行非恒等关系的下界；取 $s=4$ 并用 $S\gg N^A$ 对任意固定 $A$ 成立，即得四行的刚性。确实 $E\ge q\gg k$。[私有素数预算](prime-window-private-unit-order.md)

## 确切分式的整格与高度

令 $g=(v,S)$，$S'=S/g,v'=v/g$。比较常数和根号系数，$D=0$ 当且仅当存在整数 $h$ 使
$$
  d=hS'-cP,\qquad a=cu+hv',\qquad
  b=h(S'u-v'P)+c(2Sv-uP).                                           \tag{4}
$$
其来源是 $S(a-cu)=v(cP+d)$，而 $S',v'$ 互素。只要 $(c,h)\ne(0,0)$，这就给出非零关系。$cW+d$ 与 $c\bar W+d$ 均非零；否则 $c=d=0$。两点的像分别是不同的 $U$、$U^{-1}$，所以 $ad-bc\ne0$。

用 $P=\sqrt2 S+O(1)$ 和 $u-\sqrt2v=U^{-1}$，可得 $|Su-vP|+|2Sv-uP|\ll S/U+U\ll U$。由 $a=c(u+vP/S)+vd/S$ 得 $|c|\ll B/U$，且
$$
               |h-\sqrt2\,gc|\le g(|d|+|c|)/S\ll gB/S .
$$
若 $c\ne0$，则 $|h-\sqrt2 gc|\gg1/(g|c|)$：距离小于 1 时，将它乘以 $|h+\sqrt2 gc|$ 得非零整数 $|h^2-2g^2c^2|$，其余情况直接成立。若 $c=0$，则 $B\ge S/g$。两种情形均给 $B\gg\sqrt{SU}/g$。

反向取 $T=\lfloor\sqrt{S/(gU)}\rfloor$。下节证明 $g\le10m\ll N$，因而 $T\to\infty$。将 $0,Pg/S,\ldots,TPg/S$ 的小数部分投到 $T$ 个等长区间，可取 $1\le c\le T$ 和整数 $h$ 使 $|h-cPg/S|\le1/T$，于是 $|h|\ll gT$。代入 (4) 得到
$$
              \frac{\sqrt{SU}}{g}\ll B_{\rm exact}
                     \ll \sqrt{SU/g}.                                \tag{5}
$$
若 $g$ 有界，(5) 给出双向常数倍的高度尺度。具体地，(4) 中 $a,d,b$ 分别为 $O(UT), O(S/(gT)), O(UT)$，最后一项用到 $|Su-vP|+|2Sv-uP|\ll U$。

### 单位指数折半与分母可逆性

记 $\xi=1+\sqrt2$、$\xi^m=A_m+C_m\sqrt2$，故 $U=\xi^{2m}$、$v=2A_m C_m$。$A_m$ 为奇数，且 $\xi^3\equiv2\bmod5$、$A_0,A_1,A_2=1,1,3$，故 $5\nmid A_m$。由此 $g/2\mid C_m$（$g$ 为偶数）。置 $\alpha=h+gc\sqrt2$。上面的两条斜率界给出
$$
      |\alpha|\ll gB/U,\qquad |\bar\alpha|\ll gB/S.
$$
非零代数整数 $\beta=\alpha\xi^{-m}$ 的根号系数被 $g/2$ 整除。若这个系数非零，则
$$
      g\sqrt2\le |\beta-\bar\beta|
      \ll gB(U^{-3/2}+\sqrt U/S)\ll gB\sqrt U/S.
$$
若 $\beta$ 为非零有理整数，则 $|\alpha|\ge\sqrt U$、$B\gg U^{3/2}/g\gg S/\sqrt U$，最后一步用 $g\ll N\asymp U^2/S$。这就给出统一的初等界 $B_{\rm exact}\gg S/\sqrt U$。更精细地，两坐标折半后均为 $N^{O(1)}$，且只有素数 $2,5$ 出现在 $g$ 中。Ridout 定理将下界改善为 $N^{-o(1)}\sqrt{SU/g}$，与 (5) 的上界相合。其外部定理、所有坐标退化情形以及窗口指数的分布均在[精确高度证明](prime-window-exact-height-ridout.md)中给出。

(4) 的分母为 $cW+d=S'\alpha$。Dirichlet 构造中 $0<|K|=|\operatorname{Nm}\alpha|\ll g^2 B^2/(SU)\ll g$。所有私有 $\ell\asymp S/N$ 均大于 $|K|$ 且与 $S$ 互素，所以这个分式在每一个私有域有定义。将构造的 $(h,c)$ 除以公约数，可令它们互素。此时 $3\nmid K$，因为 $g$ 与 3 互素，而 2 在模 3 下为非平方。$G$ 除 3 外的每个素因子均为至少 $2q+1$ 的素数（10 的阶为奇素数 $q$）。故当 $g\le c_1 q$、绝对常数 $c_1$ 充分小时，所得分母也在 $\mathbb Z[\sqrt2]/(G)$ 中可逆。一般 $g$ 下，齐次等式总精确成立；若指定公共分母必须可逆，亦可取 (4) 中的 $c=0,h=1$ 得到高度 $O(S/g)$ 的确切表示。

## 三个私有素数的插值，与公共等式的代价

取三条实际的不同私有素数，$L=\ell_1\ell_2\ell_3$。在 $0\le a,b,c,d\le\lceil L^{1/4}\rceil$ 上将 $D$ 映入三域的乘积，其基数为 $L$。由鸽巢原理，重合的两个点之差给出非零四元组，且 $B\ll(S/N)^{3/4}$。刚证的初等下界排除了 $D=0$，(3) 同样排除这一高度覆盖四条私有行。

还要排除分母为零或者矩阵秩为一。每个域中的 $W$ 等于既约有理数 $n_t/U_t$ 的像，其中 $U_t=10^{qt}-1$，$|n_t|<2\cdot10^{qt}$，不同的 $t$ 给出不同的有理数。若某分母为零，分子也为零。由于 $B10^H\ll\ell$，清掉 $U_t$ 后两个整数都为零，故两个线性式分别为 $A(U_t X-n_t),C(U_t X-n_t)$，且 $|A|,|C|\le B/U_t$。在另两行，因子 $U_t X-n_t$ 的像非零：清分母的非零整数绝对值 $O(10^{2H})$ 小于各自的 $\ell$。于是另两个素数的乘积整除非零整数 $\operatorname{Nm}(A-CU)$，其绝对值却至多 $O(UB^2/U_t^2)\ll (S/N)^2 N/U_t^2=o((S/N)^2)$。矛盾。若矩阵行列式为零而各分母均非零，两个线性式是同一本原整系数线性式的整数倍 $A,C$，$|A|,|C|\le B$。这时三个素数都整除 $\operatorname{Nm}(A-CU)\ne0$，但 $UB^2\ll S^2/N=o((S/N)^3)$。故插值得到真正的一次分式。

每个 $\ell$ 都与 $G$ 互素，因为 $G\mid Q$ 且 $(p,Q)=1$。若再有完整公共等式，则 $G^2\mid\operatorname{Nm}D$。因此三处私有拟合加一处公共拟合给
$$
         G^2\ell_1\ell_2\ell_3\mid\operatorname{Nm}D.
$$
在整个 $B\le C\sqrt{SU}$ 范围内，(3) 的右侧为 $O(S^3N)$，这个除数已有 $\gg G^2 S^3/N^3$，而 $G/N^2\to\infty$。故 $D=0$。这证明了开头的公共价格。对任意大的高度，能完成三处公共、私有拟合的最低高度至少是所有确切式的最低高度：超过 $C\sqrt{SU}$ 的向量已比 (5) 给出的确切式上界大。该断言允许公共环中分母不为单位；要求单位时，下界继续成立。

**公共齐次检验下，两条仍可同时达到。** 给定同组两条不同私有行，取 $c=0$，将三个系数 $(a,b,d)$ 映到 $\mathcal O/(G)\times\mathbb F_{\ell_1}\times\mathbb F_{\ell_2}$ 中的 $aW+b-Ud$。像空间大小为 $G^2\ell_1\ell_2$。鸽巢原理给出非零向量，高度
$$
           B\ll (G^2\ell_1\ell_2)^{1/3}
               \ll G^{2/3}(S/N)^{2/3}=o((S/N)^{3/4}).
$$
因为 $q/E\le q/(8H)\to0$，数量级分离对所有晚端一致。若 $d=0$，则 $aX+b$ 在两个不同的有理数 $n_t/U_t$ 上精确为零，迫使 $a=b=0$。若 $a=0$，非零整数 $\operatorname{Nm}(b-Ud)$ 被两个素数的乘积整除，但 $UB^2=o((S/N)^2)$。所以 $ad\ne0$，$|d|<\min\ell_j$ 还保证了两个真实私有分母都可逆。因而在给定预算与一组至少两行时，**额外施加公共齐次检验**的最大可覆盖数恰为二。这个二行构造没有证明 $d$ 与整个公共模数 $G$ 互素；若另要求在公共环中能作除法，仍只有上界二。

把低预算允许的两条每 $(q,E,m)$ 相加，每个 $E$ 至多两个 $m$，晚端来自每组至多 $4N$ 条。早端 $E\le8H+Ck$ 在每个标签的行数至多 $8H+Ck+1$，对组平均的贡献为 $O(H)$。除以 $r-1$ 后得 $O(N^{9/10})$。若每个 $(E,m)$ 的 $L$ 份模型在所有 $q$ 间共用，则单个模型在任何一个 $q$ 通过公共检验，就足以让同端三个任意组的不同私有行迫使 $D=0$。同端不同组的 $qt$ 互异。于是跨候选组的平均进一步为 $O(H+kL\sqrt N)$，至少半数组满足相同量级；候选素数个数为 $\asymp N^{2/5}/k$。这些计数均不要求私有阶小。

## 公因子 $g$ 的实际时间代价

所有 $u_m$ 为奇数。$v_{2n}=2u_n v_n$，且奇数 $m$ 满足 $v_m\equiv2\bmod4$，故 $v_2(v_m)=1+v_2(m)$。模 5 有 $\eta^3=99+70\sqrt2\equiv-1$，而 $v_1,v_2$ 均非零，故 $5\mid v_m$ 恰在 $3\mid m$ 时成立。写 $m=3\cdot5^j n$、$5\nmid n$，从 $v_5(70)=1$ 开始。每次将幂指数乘以 5 时，根号系数为 $5u^4v+20u^2v^3+4v^5$，恰增加一个 5 进赋值；最后提升至 $n$ 次幂时，奇次展开的首项 $n u^{n-1}v$ 保持赋值，其余项被 $v^3$ 整除。因此 $v_5(v_m)=1+v_5(m)$ 在 $3\mid m$ 时成立。这也可对照 Lucas 序列 $v_m/2$ 的一般赋值定理。[Sanna 原论文](https://doi.org/10.1080/00150517.2016.12427821)

于是 $g\le10\cdot2^{v_2(m)}5^{v_5(m)}\le10m$。若 $m\le C N$ 且 $g\gg N^\epsilon$，则 $m$ 被某个 $h=2^j5^a\gg N^\epsilon$ 整除，$h\le C N$。这样的 $h$ 至多 $O((\log N)^2)$ 种，对应的不同 $m$ 至多 $O_\epsilon(N^{1-\epsilon}(\log N)^2)$（空范围计零）。而 $m=\lambda(E+k)+O(1)$、$\lambda=\log 10/\log(\eta^2)>0$，对固定 $m$ 只有 $O(1)$ 个可能的整数 $E$。这些坏 $m$ 在每个标签上的支出即为 (2) 的第二项，这里把阈值指数换为 $2\epsilon-o(1)$：若某份模型覆盖四条晚行则 (3) 迫使 $D=0$，由 Ridout 的高度下界又迫使 $g\ge N^{2\epsilon-o(1)}$。其余 $(q,E,m)$ 各最多三条。删掉 $i\le\lceil k/2\rceil$ 的前缀每标签花费 $O(1)$，其余实际素数互异。[实际范数在全表的互异](unit-window-lifts.md)

[Lean 核验](Formal/DecimalBlocks/PrimeWindowEndpointHeight.lean)包括确切系数格的双向参数化、分母的范数、有理根处退化的整数分解、四个系数的有限鸽巢碰撞以及公共范数平方与私有乘积的联合整除。渐近比较、分母可逆性和高度计费见上面的书面推导。附篇单列了 [Ridout 输入](prime-window-exact-height-ridout.md)。
