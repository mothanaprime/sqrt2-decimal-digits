# 用半单位和 Ridout 定理确定共端分式的高度

令 $N=10^k$、$S=10^E$、$P=\lfloor\sqrt2 S\rfloor$、$W=P+S\sqrt2$，并写 $\eta=3+2\sqrt2$、$U=\eta^m=u+v\sqrt2$、$g=\gcd(v,S)$。考虑 $1\le E<N$、$m\ge1$、$U^2\asymp SN$ 的窗口标签。以下取实际滞后允许的 $E\ge H/(2r)$，其中 $H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$。这样 $E\gg k$、$m\ll N$。所有一致估计允许依赖窗口比较式中的两个固定常数。

记 $B_{\rm ex}(E,m)$ 为使 $(aW+b)/(cW+d)=U$ 在 $\mathbb Q(\sqrt2)$ 中成立的整数四元组的最小高度 $B=\max(|a|,|b|,|c|,|d|)$，要求 $cW+d\ne0$。**对每个 $\nu>0$，一致地有**
$$
       c_\nu N^{-\nu}\sqrt{SU/g}
           \ \le\ B_{\rm ex}(E,m)\ \le\ C\sqrt{SU/g}.                   \tag{1}
$$
对于固定 $0<\epsilon<1/2$，若在标准窗口遍历 $N/2\le E<N$，能把确切表示再压到 $\sqrt{SU}\,N^{-\epsilon}$ 的候选标签数为 $N^{1-2\epsilon+o(1)}$。这给出了窗口标签的频率，实际素数行的占用另需估计。

## 整数关系和半单位

令 $S'=S/g,v'=v/g$。比较两个坐标，等式等价于存在 $(h,c)\in\mathbb Z^2\setminus\{(0,0)\}$ 满足
$$
  d=hS'-cP,\qquad a=cu+hv',\qquad
  b=h(S'u-v'P)+c(2Sv-uP).                                             \tag{2}
$$
确实 $S(a-cu)=v(cP+d)$，且 $S',v'$ 互素，随后用实坐标即可求得 $b$。若 $cW+d=0$，由 $W$ 无理得 $c=d=h=0$，故上述非零参数均给出分式。[共端分式的整数格](prime-window-endpoint-height.md)

令 $\delta=P-\sqrt2 S\in(-1,0)$、$z_0=h/g-\sqrt2 c$。由 (2) 有
$$
   d=Sz_0-c\delta,\quad a=cU+vz_0,\quad
   b=-cU\delta+z_0(S/U-v\delta).
$$
由 $a=c(u+vP/S)+vd/S$、$u+vP/S\asymp U$ 和 $U\ll S$ 得 $|c|\ll B/U$。因此 $\alpha=h+gc\sqrt2$ 在两个嵌入中满足
$$
       |\alpha|\ll gB/U,\qquad |\bar\alpha|\ll gB/S.                 \tag{3}
$$
这些估计也包括 $c=0$。反过来，令 $T=\lfloor\sqrt{S/(gU)}\rfloor$。下文给出 $g\ll N$，故 $T\to\infty$。Dirichlet 鸽巢给 $1\le c\le T$ 和整数 $h$ 满足 $|h-gc\sqrt2|\le 1/T$。以上三个显式系数式给 $B\ll UT+S/(gT)\ll\sqrt{SU/g}$，证明 (1) 的上界。

现在把 $U$ 精确开平方。写 $\omega=1+\sqrt2$、$V=\omega^m=A_m+C_m\sqrt2>0$，则 $V^2=U$、$v=2A_m C_m$、$\operatorname{Nm}V=(-1)^m$。$A_m$ 总是奇数，因为乘以 $\omega$ 把实坐标 $A$ 变为 $A+2C$。模 5 有 $\omega^3=7+5\sqrt2\equiv 2$，而 $\omega^0,\omega^1,\omega^2$ 的实坐标分别为 $1,1,3$，所以 $5\nmid A_m$。对 $E\ge1$ 得到精确的除二公式
$$
       g=\gcd(S,2C_m),\qquad g/2=\gcd(S/2,C_m).                        \tag{4}
$$
这一步不假设 $g$ 和 $C_m$ 互素。特别地 $V$ 及 $V^{-1}=(-1)^m(A_m-C_m\sqrt2)$ 在模 $g/2$ 的二次环中都是标量。已有的 Pell 赋值还给 $v_2(v)=1+v_2(m)$，以及 $v_5(v)\le1+v_5(m)$，因此 $g\le10\,2^{v_2(m)}5^{v_5(m)}\le10m\ll N$。[Pell 赋值公式](prime-stride-arithmetic.md)

令 $\gamma=\alpha/V=x+y\sqrt2\in\mathbb Z[\sqrt2]$。由 (4)，$g/2\mid y$。用 $|\bar V|=1/V$ 代入 (3) 得
$$
       |\gamma|\ll \frac{gB}{U\sqrt U},\qquad
       |\bar\gamma|\ll \frac{gB\sqrt U}{S},\qquad
       |x|+|y|\ll \frac{gB\sqrt U}{S}.                                \tag{5}
$$
最后一式用到 $U^2/S\asymp N$。以下可取 $B\ll\sqrt{SU}$，更大的 $B$ 自动满足 (1) 的下界。于是 $\max(|x|,|y|)\ll g\sqrt N\ll N^{3/2}$。这就是开平方的作用：$W$ 的实嵌入大小为 $10^E$，应用丢番图定理的两个整数只具有 $N$ 的多项式大小。

## 两个有限位的乘积下界

对任意 $\tau>0$ 和 $x,y\in\mathbb Z$、$xy\ne0$，有
$$
 |x+y\sqrt2|\,|y|\,|xy|_2 |xy|_5
       \ge c_\tau\max(1,|x|,|y|)^{-\tau},                            \tag{6}
$$
其中 $|p|_p=p^{-1}$。这里使用 Ridout 的定点有理逼近定理。也可以从 Schlickewei 的乘积形式直接取无穷位线性式 $X+\sqrt2 Y,Y$，有限位 $2,5$ 均取 $X,Y$。每一位的两个式均线性无关。[Ridout 1958 年原论文](https://www.cambridge.org/core/journals/mathematika/article/abs/padic-generalization-of-the-thuesiegelroth-theorem/184D2F54BF73AA6628E3066DE70172A3) · [Schlickewei 的数域定理，第 245–246 页](https://www.numdam.org/item/CM_1992__82_3_245_0/) · [Ridout 的 1957 年原论文](https://doi.org/10.1112/S0025579300001182)

具体地，先取互素 $x,y$，令 $\xi=x/y$、$H_0=\max(|x|,|y|)$。实目标取 $-\sqrt2$。在每个有限位 $p=2,5$，若 $p\mid y$ 则取目标 $\infty$ 并使用 $1/\xi$，否则取目标 0。对应的截短局部距离恰等于 $|xy|_p$。两处仅有四种固定的目标选择。若 $|\xi+\sqrt2|<1$，则 $H_0\asymp|y|$，Ridout 对每种选择给出只有有限多个既约分数满足局部距离之积小于 $H_0^{-2-\tau}$，乘 $|y|^2$ 即得 (6)，有限例外用正常数吸收。若 $|\xi+\sqrt2|\ge1$，则 $|x|\le(1+\sqrt2)|x+y\sqrt2|$，而 $|xy|_2|xy|_5\ge1/|xy|$，故 (6) 左边有绝对正下界。最后，将本原点乘以非零整数 $n$，乘积左侧被乘以 $(|n||n|_2|n|_5)^2\ge1$。这解释了对未约分整点的使用。[Ridout 的有理高度和局部无穷目标表述，Bilu 第 3 页](https://www.numdam.org/item/AST_2008__317__1_0.pdf#page=4)

当 $xy\ne0$ 时，由 $g/2\mid y$ 且 $g$ 仅含素因子 2、5，有 $|xy|_2|xy|_5\le2/g$。结合 (5) 得
$$
              N^{-o(1)}\le |\gamma|\,|y|\,|xy|_2|xy|_5
                       \ll \frac{gB^2}{SU}.                            \tag{7}
$$
左边表示对任意 $\nu>0$ 有依赖 $\nu$ 的常数下界 $c_\nu N^{-\nu}$，因而可给 (1) 中任意指定的损失指数。若 $y=0$，则 $\gamma$ 是非零整数，(5) 给 $B\gg U^{3/2}/g\gg\sqrt{SU/g}$，用到 $g\ll N\asymp U^2/S$。若 $x=0$ 而 $y\ne0$，则 $|\gamma|\ge g/\sqrt2$，从而 $B\gg U^{3/2}\gg\sqrt{SU/g}$。至此 (1) 对所有窗口标签成立。该下界不提供 Ridout 常数的有效数值。

对较粗的阈值还可完全避开 Ridout。若 $y\ne0$，则 $|y|\ge g/2$，直接由 (5) 得 $B\gg S/\sqrt U$；若 $y=0$ 则 $U^{3/2}/g\gg S/\sqrt U$。所以一致地 $B_{\rm ex}\gg S/\sqrt U\asymp S^{3/4}N^{-1/4}$。自然高度的确切表示在大私有素数下分母可逆也有直接证明：$\operatorname{Nm}(cW+d)=(S/g)^2(h^2-2g^2c^2)$，括号为非零整数，绝对值由 (3) 至多 $C g^2 B^2/(SU)$。当 $B\ll\sqrt{SU}$ 时，任何 $\ell\gg g^2$ 且 $\ell\nmid10$ 都不会整除该范数；采用 Dirichlet 上界时用 $\ell\gg g$ 即可。

## 可表示的标签与被检出的原行

对 $X\ge2$，满足 $g\ge X$ 的不同 $m\le C N$ 至多 $O(N\log(2X)/X)$ 个。事实上，$2^{v_2(m)}5^{v_5(m)}\ge X/10$ 且整除 $m$。在全部 $2^j5^a\ge X/10$ 上累加 $CN/(2^j5^a)$ 即可。对 $2^j\le X$ 的每个 $j$，从最小允许的 $a$ 开始求几何级数，每个 $j$ 贡献 $O(1/X)$；其余 $j$ 的尾和也为 $O(1/X)$。每个 $m$ 只有 $O(1)$ 个可能的 $E$，因为
$$
              m=\lambda(E+k)+O(1),\qquad
              \lambda=\frac{\log 10}{2\log\eta}\in(0,1).
$$

若 $B_{\rm ex}\le\sqrt{SU}\,N^{-\epsilon}$，则 (1) 推出 $g\ge N^{2\epsilon-o(1)}$，因此这样的窗口标签至多有 $N^{1-2\epsilon+o(1)}$ 个，固定 $\epsilon>1/2$ 时对充分大的 $k$ 为零。下界可在任一列标准标签 $m(E)=\lfloor\lambda(E+k)+c_0\rfloor$ 上检验，$c_0$ 为固定实数。这样的标签有 $U^2\asymp SN$。当 $E$ 依次取 $[N/2,N)$ 内所有整数时，$m(E)$ 因每步增加 0 或 1 而遍历一个长 $\asymp N$ 的连续整数区间。若 $0<\epsilon<1/2$，选二的幂 $2^a\asymp N^{2\epsilon}$，其下限常数大到足以吸收 (1) 的上界常数。该区间内有 $\gg N^{1-2\epsilon}$ 个 $2^a$ 的倍数。它们满足 $v_2(v)=1+v_2(m)\ge a$ 且 $E\ge a$，故 $g\ge2^a$，Dirichlet 上界保证所需的低高度确切表示。这样得到匹配的标签计数，无需假设任何标签上存在素数行。

在每个 $(q,E,m)$ 中至多指定 $L$ 个高度 $\le\sqrt{SU}\,N^{-\epsilon}$ 的非零四元组，允许看到数据后再选。统计在自己私有理想中符合其中至少一个关系的真实素数行。对每个候选 $q$，它们的组平均为
$$
      O_{\epsilon}\big(1+L N^{9/10}+N^{1-2\epsilon+o(1)}\big).        \tag{8}
$$
在有低高度确切表示的标签上，每个右端最多有 $r-1$ 种滞后，直接全部计入再除以 $r-1$。对于其余标签，令 $D=aW+b-U(cW+d)\ne0$。两个实嵌入给 $|\operatorname{Nm} D|\ll S U B^2\ll S^3N$。四个不同的完整素数范数如都满足同一关系，则其乘积 $\gg(S/N)^4$ 整除这个非零范数。这和 $E\gg k$ 矛盾。所以每个所选关系每桶至多命中三行。每个 $E$ 只有 $O(1)$ 个允许的 $m$，合计组平均 $O(LN/r)$。必要时先按每滞后 $O(1)$ 条扣去起点最早的行，以使用[晚期素数范数全表互异](unit-window-lifts.md)；(8) 已包括这笔支出。[每桶共同分式的计数条件](prime-window-endpoint-height.md)

若每条行只指定一个至少贡献固定 $\theta>0$ 对数份额的私有素因子，仍用原行的 $z$ 与范数定义平衡指数 $m$。任何固定 $j\theta>3$ 个互异私有素数的乘积 $\gg_\theta (S/N)^{j\theta}$ 同样超出 $S^3N$。于是每个非确切关系至多容纳 $j-1$ 个这样的行，(8) 的隐常数增加对 $\theta$ 的依赖。取 $\theta=1/2$ 时可用 $j=7$。这里每个桶使用同一份指定列表；若每条行可以自选分式，则单个剩余域中的元素总有普通有理表示，高度 $O(\sqrt\ell)$。

## 任意整数进制与实二次 Pell 单位的高度定理

**定理。** 固定整数进制 $b_0\ge2$、非平方整数 $D>1$ 和单位 $\eta=u_0+v_0\sqrt D>1$，其中 $u_0,v_0\in\mathbb Z$，$\sigma=u_0^2-Dv_0^2\in\{1,-1\}$。令 $N=b_0^k$、$S=b_0^E$、$P=\lfloor\sqrt D\,S\rfloor$、$W=P+S\sqrt D$。对整数 $m\ge1$ 写 $U=\eta^m=u+v\sqrt D$、$g=\gcd(S,v)$。以相同的整数系数最大值定义确切分式 $(aW+b)/(cW+d)=U$ 的最小高度 $B_{\rm ex}$。取 $N^{1/3}\le E<N$ 和任意固定的 $0<c_1<c_2$。对所有 $c_1SN\le U^2\le c_2SN$ 的标签，每个 $\nu>0$ 均有
$$
 c_\nu N^{-\nu}\sqrt{SU/g}\ \le\ B_{\rm ex}(E,m)\ \le\ C\sqrt{SU/g}. \tag{10}
$$
常数可依赖 $b_0,D,\eta,c_1,c_2$。$N^{1/3}$ 包含上面的实际窗口；证明也适用于 $E/k\to\infty$ 的窗口。无须 $D$ 平方自由。所用环始终是自由秩二的整环 $\mathcal O=\mathbb Z[\sqrt D]$。

**固定进制素因子上的赋值。** 记 $\mathcal P=\{p:p\mid b_0\}$。对 $p\in\mathcal P$，令 $t_p$ 为 $\eta$ 在有限群 $(\mathcal O/p\mathcal O)^\times/\mathbb F_p^\times$ 中的阶。于是 $p\mid v_m$ 当且仅当 $t_p\mid m$，其中 $v_j$ 表示 $\eta^j$ 的第二坐标。写 $\eta^{t_p}=A+B\sqrt D$，则 $B\ne0$、$p\mid B$ 且 $p\nmid A$。对一切 $n\ge1$ 有
$$
                  v_p(v_{t_p n})=v_p(B)+v_p(n).                      \tag{11}
$$
对与 $p$ 互素的指数，将 $(A+B\sqrt D)^n$ 展开。第二坐标的首项 $nA^{n-1}B$ 的赋值为 $v_p(B)$，其余项都含 $B^3$。对奇素数 $p$ 取指数 $p$，中间奇次项均被 $pB^3$ 整除，最后一项被 $B^p$ 整除，故只有首项的赋值是 $1+v_p(B)$。对 $p=2$，平方后的第二坐标恰为 $2AB$，其中 $A$ 为奇数。每次提升后首坐标仍与 $p$ 互素，因为范数为 $\pm1$。逐次提升即得 (11)。这个证明包括 $t_p=1$、$p\mid D$ 及模 $p$ 的二次环含幂零元的情况。由 (11)，
$$
                     g\le C_{\eta,b_0}\prod_{p\in\mathcal P}p^{v_p(m)}
                       \le C_{\eta,b_0} m\ll N.                       \tag{12}
$$

**高度证明。** (2) 中以 $D$ 替代实坐标式的 $2$ 即得一般参数化。若 $\delta=P-\sqrt D\,S$、$z_0=h/g-c\sqrt D$，则 $d=Sz_0-c\delta$、$a=cU+vz_0$、$b=-cU\delta+z_0(S\bar U-v\delta)$，其中 $|\bar U|=U^{-1}$。因此 (3) 及 Dirichlet 上界照常成立。写 $m=2n+j$、$j\in\{0,1\}$、$V=\eta^n$，则 $V\asymp\sqrt U$、$|\bar V|=1/V$。将 $\alpha=h+gc\sqrt D$ 除以 $V$ 得 $\gamma=x+y\sqrt D\in\mathcal O$，其两个嵌入和坐标满足 (5)。取 $B\ll\sqrt{SU}$ 后，(12) 给 $|x|+|y|\ll N^{3/2}$。

在 $\mathcal O/g\mathcal O$ 中，$\alpha$ 与 $U^{-1}$ 均为标量，故 $\eta^{-j}\gamma^2=\alpha^2 U^{-1}$ 的第二坐标被 $g$ 整除。若 $j=0$，得到 $g\mid 2xy$。若 $j=1$，得到 $g\mid 2u_0xy-v_0(x^2+Dy^2)$。取 $\Delta^2=\sigma$，则
$$
 (v_0x-(u_0+\Delta)y)(v_0x-(u_0-\Delta)y)
         =-v_0\big(2u_0xy-v_0(x^2+Dy^2)\big).                       \tag{13}
$$
对每个 $p\in\mathcal P$，偶数情形取 $L_1=2X,L_2=Y$，奇数情形取 (13) 左侧两个因子。在每种情形 $\prod_{p\in\mathcal P}|L_1(x,y)L_2(x,y)|_p\le 1/g$。奇数情形的行列式为 $2v_0\Delta\ne0$。当 $\sigma=-1$ 时可在各个 $\overline{\mathbb Q}_p$ 中任选 $i$ 的嵌入，乘积仍是同一个有理整数；行列式被 $p$ 整除也不影响其非零性。

在无穷位取 $X+\sqrt D\,Y,Y$。Schlickewei 对有理整数解的乘积定理允许分别选取各有限位上的代数系数嵌入。对固定奇偶性的非零整点，若各线性因子非零，则局部值乘积 $\gg_\tau\max(1,|x|,|y|)^{-\tau}$。确实，定理只留下有限条有理直线和有界解；固定直线上整数倍 $l$ 的乘积缩放率为 $(|l|\prod_{p\in\mathcal P}|l|_p)^2\ge1$。如果某个局部因子恰为零，有非零有理点的核是一条固定有理直线，其本原整向量 $(x_*,y_*)$ 满足 $x_*+y_*\sqrt D\ne0$，因此 $|\gamma|\gg_{D,\eta}1$。这给出 $B\gg U^{3/2}/g\gg\sqrt{SU/g}$。在其余情形，乘积上界由 (5) 给出 $O(gB^2/(SU))$，即得 (10)。[Schlickewei，第 245–246 页，公式 (1.3) 及其对有理整点的陈述](https://www.numdam.org/item/CM_1992__82_3_245_0.pdf#page=3)

对于 $\sqrt2$ 和 $\eta=3+2\sqrt2$，另可在所有进制中取 $V=(1+\sqrt2)^m=A_m+C_m\sqrt2$。模 $g$ 有 $(x,y)\equiv(-1)^m h(A_m,-C_m)$，且 $g\mid 2A_mC_m=v$，直接得到 $g\mid2xy$。十进制证明用到的较强整除 $g/2\mid y$ 来自 (4)。

**标签计数。** 设 $s=\#\mathcal P$。由 (12)，$m\le CN$ 且 $g\ge X$ 的候选指数个数为 $O_{b_0,\eta}(N(1+\log X)^{s-1}/X)$，其中 $X\ge2$。事实上，在 $[R,2R)$ 内，所有 $\mathcal P$-光滑整数中，选定前 $s-1$ 个素数的指数有 $O_{b_0}((1+\log R)^{s-1})$ 种方式，最后一个指数只有 $O_{b_0}(1)$ 个选择。对这些整数 $d\ge X/C_{\eta,b_0}$ 的倍数以 $CN/d$ 计费，再按二倍区间求和。由 (10)，固定 $\epsilon>0$ 时满足 $B_{\rm ex}\le\sqrt{SU}\,N^{-\epsilon}$ 的标签总数至多 $N^{1-2\epsilon+o(1)}$，当 $\epsilon>1/2$ 时最终为零。这里 $m=\lambda_{b_0}(E+k)+O(1)$，$\lambda_{b_0}=\log b_0/(2\log\eta)>0$，所以每个指数只配 $O(1)$ 个右端。

对于 $0<\epsilon<1/2$，若 $\lambda_{b_0}\le1$，上述指数在 $E\in[N/2,N)$ 的每列标准标签 $\lfloor\lambda_{b_0}(E+k)+c_0\rfloor$ 上可达。固定 $p\mid b_0$，取 $p^a\asymp N^{2\epsilon}$，使前置常数足够大；该列覆盖一段长 $\asymp N$ 的连续整数，内有 $\gg N^{1-2\epsilon}$ 个 $t_p p^a$ 的倍数，其中 (11) 保证 $g\ge p^a$，(10) 上界适用。对于任意 $\lambda_{b_0}>0$，同样的下界适用于包含整个宽度 $|m-\lambda_{b_0}(E+k)-c_0|\le\lambda_{b_0}/2$ 的候选表。对每个内部的目标 $m$ 将 $(m-c_0)/\lambda_{b_0}-k$ 舍入为整数 $E$ 即可。这个宽表结论只计候选标签。

当 $b_0$ 有两个不同素因子 $p_1,p_2$ 时，即使 $\lambda=\lambda_{b_0}>1$，任一固定 $c_0$ 的单列 $\lfloor\lambda(E+k)+c_0\rfloor$ 在 $N/2\le E<N$ 上也达到 $\gg N^{1-2\epsilon}$ 的下界。取 $X=C_0 N^{2\epsilon}$ 使 Dirichlet 常数可被吸收，令 $t=\operatorname{lcm}(t_{p_1},t_{p_2})$。令 $a$ 从 $0$ 到 $\lceil\log X/\log p_1\rceil$，取最小非负 $j_a$ 使 $p_1^a p_2^{j_a}\ge X$，并设 $d_a=t p_1^a p_2^{j_a}$。各 $d_a\asymp X$，相邻两项比值写成既约分数后分子分母都有固定上界；首尾分别是 $t$ 乘以 $p_2$ 的幂和 $p_1$ 的幂，所以 $\gcd_a d_a=t$。每个 $d_a$ 的倍数 $m$ 由 (11) 同时给出两种素因子的整除，所以晚端 $E$ 的 $g\ge p_1^a p_2^{j_a}\ge X$。

求单列中的倍数时，让 $m=d_a l$ 遍历 $[2\lambda N/3,3\lambda N/4]$ 内的倍数，$l$ 遍历一段 $M_a\asymp N/X$ 个连续整数。若 $\{(m-c_0)/\lambda\}$ 落在某个固定开区间 $I$ 的内部，$\overline I\subset(1-1/\lambda,1)$，则 $[(m-c_0)/\lambda,(m+1-c_0)/\lambda)$ 内有整数 $E+k$，且 $N/2\le E<N$。下述初等旋转估计与起点及平移一致：对固定 $I$ 有常数 $c>0,C>0$ 和整数 $J\ge1$，若 $\{l\beta+\xi\}$ 的 $M$ 个连续项中少于 $cM$ 个落入 $I$，则存在 $1\le h\le J$ 满足 $\|h\beta\|\le C/M$。证明可取 $I$ 内非负的连续周期函数 $f\le1$，积分 $\mu>0$，用次数 $J$ 的三角多项式一致逼近至 $\mu/8$。若所有 $1\le h\le J$ 的距离均超过 $C/M$，由有限几何级数，每个非零频率的平均绝对值至多 $1/(2C)$；按该固定多项式的系数和选 $C$，$f$ 的平均值至少 $\mu/2$。

若所有 $d_a$ 的这段旋转均少于 $cM_a$ 个落点，取 $K=\operatorname{lcm}(1,\ldots,J)$，便有整数 $n_a$ 满足 $|n_a-Kd_a/\lambda|\ll X/N$。对相邻两项，取有界正整数 $u,w$ 使 $ud_a=wd_{a+1}$。整数 $un_a-wn_{a+1}=O(X/N)=o(1)$，故恰为零。所有 $n_a/d_a$ 因此相同，其既约分母整除 $t$，而它与 $K/\lambda$ 的距离为 $O(1/N)$。这不可能对任意大的 $N$ 成立，因为 $\lambda$ 无理：若 $\lambda\in\mathbb Q$ 则 $\eta$ 的某个正偶次幂等于 $b_0$ 的正整数次幂，取范数即矛盾。故至少一个 $d_a$ 给出 $\gg N^{1-2\epsilon}$ 个目标标签。对于 $b_0$ 只有一个素因子且 $\lambda>1$ 的情形，上面的全宽候选表下界仍适用。

对于最后的单素因子 $b_0=p^s$ 且 $\lambda>1$，每列标准标签对所有 $0<\epsilon<1/2$ 在**正下密度**的 $k$ 上仍给匹配计数，对足够小的固定 $\epsilon$ 则所有充分大的 $k$ 均可。沿用旋转估计中的 $K$，设 $\xi=K t_p/\lambda$、$a(k)=\lceil\log_p(C_0N^{2\epsilon})\rceil$、$d=t_p p^{a(k)}$。Matveev 定理给固定有效 $A\ge1$，使 $\|p^a\xi\|\gg p^{-Aa}$。因为乘上 $\log b_0$ 后，这个距离对应非零实对数型 $2Kt_p p^a\log\eta-n\log b_0$，其整数系数大小为 $O(p^a)$。对每个 $h\le J$，$\|h d/\lambda\|\ge K^{-1}\|p^{a(k)}\xi\|$，故当 $2\epsilon(A+1)<1$ 时，$M\asymp N^{1-2\epsilon}$ 已使所有非零频率满足上述几何级数估计。[Matveev 的对数线性形式定理](https://www.mathnet.ru/eng/im314)

为处理所有 $0<\epsilon<1/2$，称 $a_*$ 为好指数若 $\|p^{a_*}\xi\|>c_p=1/(2p+2)$。若 $l,\ldots,L$ 均非好，令 $n_a$ 为 $p^a\xi$ 的最近整数。则 $|n_{a+1}-pn_a|\le(p+1)c_p<1$，所以误差每次精确扩大 $p$ 倍。首项误差 $\gg p^{-Al}$，末项误差 $\le c_p$，给 $L-l\le Al+O(1)$。因此对每个充分大的截点 $T$，都能找到 $a_*\le T$ 且 $a_*\gg T$ 的好指数。取固定 $2\epsilon<\rho<1$。对 $\rho a_*\le a\le a_*$，有
$$
 \|p^a\xi\|\ge c_p p^{a-a_*},\qquad
 p^{(1/(2\epsilon)-1)a}\|p^a\xi\|\ \ge\ c_p p^{a/(2\epsilon)-a_*}.
$$
右边随 $a_*$ 一致趋于无穷，而对 $a=a(k)$ 有 $M\asymp p^{(1/(2\epsilon)-1)a}$。故整个区间中所有这类 $k$ 的标准单列均给 $\gg N^{1-2\epsilon}$ 个标签。给定任意充分大的 $k_0$，取 $T=a(k_0)-2$；由 $a(k)=2\epsilon s k+O(1)$，上述好区间贡献 $\gg_\epsilon k_0$ 个 $k\le k_0$。正下密度因此成立，毋需假设对数比在进制 $p$ 中的数字频率。

对其他 $D,b_0$ 的实际行，(8) 的组合计费适用于如下明确条件：每端每组至多 $r-1$ 条，每端允许 $O(1)$ 个 $m$，各桶的被指定私有素数互异，完整范数的大小 $\asymp S/N$（或已指定固定对数份额 $\theta$ 的私有素因子），每桶共用至多 $L$ 个分式。两个嵌入仍给非确切剩余的范数 $\ll S U B^2$；其余计数与 (8) 相同。一般高度定理自身不提供这些素数的实际占用频率。

## 各端点共用的分母范数

延续 (10) 的 $b_0,D,\eta,E,m$，记 $B_0=\sqrt{SU/g}$、$s=\omega(b_0)$，候选素数 $q\in(H/(2r),H/r]$。每个尺度可舍去 $O((\log N)^s)$ 个 $q$，使每个端点标签 $(E,m)$ 均有一份与 $q$ 无关、系数高度 $\ll B_0$ 的确切分式，其分母在所有保留 $q$、所有整数 $t\ge1$ 的环 $\mathcal O/(\Phi_q(b_0^t))$ 中可逆。在任一剩余特征 $\ell\nmid b_0$、$\ell\gg(S/N)^\theta$ 的私有素数域中也可逆，$\theta>0$ 是任意预先固定的常数。因此涵盖了该窗口的每条完整素数范数行及其固定对数份额的私有素因子。

若还要求在模 $(b_0-1)\Phi_q(b_0^t)$ 的整个二次环中可逆，可取高度 $B_0N^{o(1)}$，仍只舍去 $O((\log N)^s)$ 个 $q$；若每个 $p\mid b_0-1$ 均使 $\mathcal O/p\mathcal O$ 为域，则此处也有 $\ll B_0$ 的常数倍高度。对任意固定 $\epsilon>0$，允许高度 $\ll_\epsilon B_0N^\epsilon$ 后，两种公共模数及所有私有域均只需舍去 $O_\epsilon(1)$ 个候选 $q$。取 $t=1$ 给原始公共模数 $b_0^q-1$。对所有 $t$ 的结论涉及实际因子 $(b_0-1)\Phi_q(b_0^t)\mid b_0^{qt}-1$。

**每个 $g$ 只需一至两种格。** 若 $g>1$，在有限商群 $(\mathcal O/g\mathcal O)^\times/(\mathbb Z/g\mathbb Z)^\times$ 中记 $z=[\eta]$，令 $e$ 为它的阶。因为 $\eta^m=u+v\sqrt D$ 且 $g\mid v$，其模 $g$ 的像是标量单位：从 $u^2-Dv^2=\pm1$ 得 $u^2\equiv\pm1\bmod g$，所以即使 $g$ 是合数也有 $(u,g)=1$。令 $m=2n+j$、$j=0,1$，$V=\eta^n$。若 $n_0$ 为 $n$ 模 $e$ 的最小非负剩余，则 $e\mid 2n_0+j$ 且 $0\le2n_0+j<2e$。故 $2n_0+j$ 只能取 $0$ 或 $e$。合并奇偶情形，$[V]$ 一共至多有两个取值。这里仅在 $\eta$ 生成的循环子群中计数。$g=1$ 时直接取唯一的格 $\mathcal O$。

若 $b_0$ 为偶数，每个出现的 $g$ 实际只需一种 $[V]$。因为 $\mathcal O/2\mathcal O=\mathbb F_2[X]/((X-d)^2)$，其中 $d=D\bmod2$，单位群的阶为二，故 $t_2=1$ 或 $2$。晚端 $v_2(S)\gg k$ 或至少 $v_2(S)/k\to\infty$，由 (11) 知 $g$ 捕获了 $v_2(v_m)$ 的全值。若 $2\nmid v_m$，则 $t_2=2$ 且 $m$ 为奇数；在其他情形 (11) 从 $v_2(g)$ 唯一确定 $v_2(m)$。奇数 $m$ 时 $2n_0+1=e$；偶数 $m$ 且 $e$ 奇时 $n_0=0$；偶数 $m$ 且 $e$ 偶时，$n_0=0$ 或 $e/2$ 由 $m/e$ 的奇偶性决定。奇进制确有两种类的例子：$b_0=3,D=2,\eta=3+2\sqrt2$ 时，$m\equiv2,4\bmod12$ 两类均有 $g=3$，$[V]$ 分别为 $[\eta]$ 和 $1$。

给定其中一种类，取格 $\Lambda=\{\beta\in\mathcal O: V\beta\bmod g\text{ 为标量}\}$。它只依赖 $g$ 和该类。乘以单位 $V$ 在 $\mathcal O/g\mathcal O$ 上双射，标量子群有 $g$ 个元素，全环有 $g^2$ 个，所以 $[\mathcal O:\Lambda]=g$。以
$$
       \beta\longmapsto\big(\sqrt{N/g}\,\beta,\ 
                            \bar\beta/\sqrt{gN}\big)                  \tag{14}
$$
作两个实嵌入的伸缩，像格的基本面积为 $2\sqrt D$。Minkowski 凸体定理给出长度有界的最短非零向量；它在 $\Lambda$ 中本原。选定该 $\beta$，对同类的每个标签令 $\alpha=V\beta=h+gc\sqrt D$，再用 (2) 恢复四个系数。由 (3) 及其反向坐标估计，若 (14) 的长度为 $L$，则系数高度 $\asymp L B_0$。具体地，$|\alpha|\ll LgB_0/U,\ |\bar\alpha|\ll LgB_0/S$ 先给 $|c|\ll L B_0/U$ 和 $|h/g-c\sqrt D|\ll LB_0/S$，代入 (2) 即得上界；(3) 给下界。由于 $U$ 与 $\bar U$ 互异，且两个共轭输入处的分母都非零，该一次分式行列式非零。[Minkowski 的格凸体与逐次极小值定理](https://arxiv.org/abs/math/0204158)

分母为 $(S/g)\alpha$，其范数除去 $(S/g)^2$ 和单位号后是同一个非零整数 $K=\operatorname{Nm}\beta$；由 (14)，$|K|\ll gL^2$。当 $L\ll1$ 或 $L=N^{o(1)}$ 时 $|K|\le N^{1+o(1)}$，远小于上述私有素数。对于任一整模 $M$ 与 $b_0$ 互素，$K$ 与 $M$ 互素即保证分母可逆，可直接用共轭除以范数。$\Phi_q(b_0^t)$ 总与 $b_0$ 互素。若 $p\mid \gcd(K,\Phi_q(b_0^t))$，则 $b_0^t\equiv1\bmod p$ 时 $p=q$；其余情形中 $b_0^t$ 在 $\mathbb F_p^\times$ 的阶为 $q$，故 $q\mid p-1$。因此对每个 $K$ 舍去整除 $\prod_{p\mid K}p(p-1)$ 的 $q$ 即可，对所有 $t$ 同时成立。该积至多 $|K|^2$，即使 $|K|=1$ 也适用。每个 $K$ 至多排除 $O(1)$ 个 $q\asymp N^{2/5}$；由 (12)，不同 $g$ 只有 $O((\log N)^s)$ 个。

**附加固定因子 $b_0-1$。** 当 $\mathcal O/p\mathcal O$ 为域时，$p\mid\operatorname{Nm}\beta$ 蕴含 $\beta\in p\mathcal O$。由于 $p\nmid g$，这样的 $\beta$ 必属于 $p\Lambda$，违背所选本原性。因此上述惯性条件下自然高度足够。对任意 $b_0$，用 (10) 对一个实现该格的 $(E,m)$ 得到 (14) 中最短长度 $\gg N^{-o(1)}$。将最短向量补为格基并从第二向量减去适当的整数倍，第二向量的平行分量至多最短长度的一半，垂直分量为基本面积除以最短长度。因此可取长度均为 $N^{o(1)}$ 的格基。令 $B'=b_0-1$。由于 $(B',g)=1$，格基在 $\mathcal O/(B')$ 中的坐标矩阵行列式 $\pm g$ 为单位，故若 $B'>1$，可取两个小于 $B'$ 的非负系数使 $\beta\equiv1\bmod B'\mathcal O$。此时 $K\equiv1\bmod B'$，其余论证相同。$B'=1$ 无附加要求。

**将例外数降为常数。** 固定 $\delta>0$。将 $g$ 的每个正素因子指数 $a$ 向上舍入到宽度 $h=\max(1,\lfloor\delta\log N/\sum_{p\mid b_0}\log p\rfloor)$ 的倍数 $a'$，零指数仍取零。若 $p=2$ 且 $j=1$，保留原指数；这时它由 (11) 有固定上界。由此 $g\mid g'\le N^\delta g$，且 $g'$ 仅有 $O_\delta(1)$ 个可能值。

对奇素数 $p\mid g$，令 $e_a$ 为模 $p^a$ 的 $\eta$ 标量商类的阶。由 (11)，若 $c_p=v_p(v_{t_p})$，则 $e_a=t_p p^{\max(0,a-c_p)}$。因此 $e_{a'}/e_a$ 为奇数。给定原类 $n\bmod e_a$，有 $e_a\mid 2n+j$；可以选择 $n'\equiv n\bmod e_a$ 使 $2n'+j\equiv0\bmod e_{a'}$，只须模那个奇数解一次系数为二的一元同余。模 $e_{a'}$ 至多两个这样的平方根方向。在模 $p^{a'}$ 的格条件中令 $\eta^{n'}\beta$ 为标量。若 $p=2$、$j=1$ 则用原条件。若 $p=2$、$j=0$，在模 $2^{a'}$ 的格条件中直接令 $\beta$ 为标量。事实上，对 $c_2=v_2(v_{t_2})$，$V=\eta^n$ 已在模 $2^{\max(0,a-c_2)}$ 为标量：$a\le c_2$ 时自动成立，$a>c_2$ 时 $e_a/2\mid n$ 且 $e_{a-1}=e_a/2$。所以对偶进制取固定 $T=2^{c_2}$，对奇进制取 $T=1$，便总有 $V T\beta$ 在模 $g$ 为标量。$T$ 与 $b_0-1$ 及所有圆分因子均互素。

各素数处条件合成一个指数为 $g'$ 的格 $\Lambda'$，每个 $g'$ 只有 $O_{b_0}(1)$ 种条件组合，因为每处至多两种方向。只留至少一个原始标签实现的组合。令 (14) 中的 $g$ 换作 $g'$。对实现该组合的每个原始标签，总有 $T\Lambda'\subset\Lambda$，且 $\beta\in\Lambda'$ 的新长度若为 $L'$，则 $T\beta$ 在原来的伸缩下长度 $\ll\sqrt{g'/g}\,L'$。因此任意一个实现标签结合 (10) 即得新最短长度 $\gg\sqrt{g/g'}\,N^{-o(1)}\gg N^{-\delta/2-o(1)}$。同一面积与短格基论证给出一个长 $\ll N^{\delta/2+o(1)}$ 的非零 $\beta$，能满足 $\beta\equiv1\bmod (b_0-1)\mathcal O$（若 $b_0=2$ 则免除此条件）。分母去掉进制素因子后的可能素因子来自 $\operatorname{Nm}\beta$，它的大小至多 $g'N^{\delta+o(1)}\le N^{1+2\delta+o(1)}$。新分式高度 $\ll B_0N^{\delta+o(1)}$。只有 $O_\delta(1)$ 个所选范数，各自排除 $O_\delta(1)$ 个 $q$，取 $0<\delta<\epsilon$ 即得完整公共模数的常数例外结论。只考虑 $\Phi_q(b_0^t)$ 时直接用新格的最短向量，便有 $\ll B_0N^{\delta/2}$ 的高度。十进制的单范数构造及有限尺度复算见[共用分母](prime-window-unit-denominators.md)。

取任意 $w(N)\to\infty$，令舍入宽度为 $\max(1,\lfloor\log N/w(N)\rfloor)$，同一证明给出 $g'/g\le N^{o(1)}$、至多 $O((1+w(N))^s)$ 种舍入导子。因此在完整公共模数和所有私有域上，允许 $B_0N^{o(1)}$ 高度时，例外步长数的上界可以任意慢地趋于无穷。这里使用的是 (10) 在全部原始标签上一致的下界。

## 三个完整素数的非确切关系

另设 $E>8H$，同一 $(E,m)$ 有三个不同的完整素数范数 $\ell_j=|\operatorname{Nm} z_j|$，且 $D\ne0$ 在三处理想 $(z_j)$ 中均为零。则
$$
        B\ \ge\ c_\nu S^{3/4}N^{-7/4-\nu}\sqrt g
             \qquad(\nu>0).                                          \tag{9}
$$
三处理想两两互素，其乘积为 $(z_1z_2z_3)$，所以
$$
                        \beta=\frac{V^3D}{z_1z_2z_3}
                           =x'+y'\sqrt2\in\mathbb Z[\sqrt2]\setminus\{0\}.
$$
这里确实需要三个完整素数范数，单取各 $z_j$ 的一个因子无法推出该商为整。由于 $g/2\ll N$ 仅有两种十进素因子，$E>8H$ 保证 $g/2\mid10^{i_j}$。模 $g/2$ 的二次环里，每个 $z_j\equiv p_j$ 都是标量单位，因为 $(p_j,Q_j)=1$。$W,U,V$ 均为标量。将定义式乘回，得到 $g/2\mid y'$；$g/2=1$ 时这一整除自动成立。

第一嵌入中 $|D|\ll BSU$、$|z_j|\asymp S$，第二嵌入中 $|\bar D|\ll B$、$|\bar z_j|\asymp 1/N$。因此
$$
  |\beta|\ll BU^{5/2}/S^2,\qquad
  |\bar\beta|\ll BN^3/U^{3/2},\qquad |x'|+|y'|\ll BN^3/U^{3/2}.
$$
第三式用到 $U^4/(S^2N^3)\asymp 1/N$。同样可设 $B\ll\sqrt{SU}$，从而两坐标均为 $O(N^{5/2})$。若 $x'y'\ne0$，向 (6) 代入这两个坐标给
$$
        N^{-o(1)}\ll|\beta|\,|y'|\,|x'y'|_2|x'y'|_5
                      \ll \frac{B^2 U N^3}{gS^2},
$$
即得 (9)。若有一个坐标为零，则 $|\beta|\ge1$，给 $B\gg S^2/U^{5/2}\asymp S^{3/4}N^{-5/4}$，因 $g\ll N$ 这也足够。该估计在共因子 $g$ 为多项式大小时提高三素数非确切关系的下界；它是对既有三行的结论。

[Lean 源码](Formal/DecimalBlocks/PrimeWindowHeightRidout.lean)核验 $\omega^2=\eta$、Pell 系数平方公式、$A_m$ 在 2 和 5 处可逆、十进公因子的除二恒等式、乘半单位后的二坐标与范数恒等式，以及 (7)、(9) 的两种乘积上界。一般进制与一般 $D$ 的模块还核验了 $g\mid2xy$ 所需的同余乘积、平方及共轭单位乘平方的第二坐标、(13) 的线性因子分解与行列式，以及相邻光滑模数的取整相容性。各素数的完整赋值计算、Ridout 与子空间定理的调用，以及渐近行数计费由书面证明给出。
