# 从多个真实范数的近关系到两个精确整数等式

取原表的物理行，允许不同尺度与不同候选素步长。记 $Q_j=10^{E_j}-10^{i_j}$、$d_j=E_j-i_j$、$e_j=P_j-\sqrt2 Q_j$、$F_j=P_j^2-2Q_j^2=\sigma_j\ell_j$。取内点误差 $1/(10N_j)\le |e_j|<1/N_j$。这里的 $\ell_j=|F_j|$ 可以是合数。下面的恒等消元本身也不要求既约。

**定理。** 固定项数 $m\ge1$ 和 $0<\varepsilon<1/4$。存在正数 $\rho,\kappa$，使所有充分大的 $X$ 和 $X^{1-\rho}\le\ell_j\le X$ 同时有如下性质。从这些行的下标可以选出一个非负整数 $I$，对每行取一个正整数 $M_j$，具体为 $10^{I}M_j=Q_j$（短滞后）或 $10^{I}M_j=10^{E_j}$（长滞后）。对**所有** $|c_j|\le X^\kappa$ 的整数系数，
$$
 \left|\sum c_j F_j\right|\le X^{1-\varepsilon}
 \quad\Longrightarrow\quad
 \sum c_j M_jP_j=\sum c_j M_jQ_j=0.                                      \tag{1}
$$
对于正的绝对范数，把各自行符号纳入系数即可。

令 $Y=\log_{10}X$，取 $C=1000(m+1)$、$\theta_h=(\varepsilon/4)C^{-h}$（$0\le h\le m+1$），可取 $\rho=\kappa=\theta_{m+1}/(100 C)$。由 $q\gg N^{2/5}$、$q\le E<N$ 和内点误差，
$$
 \log_{10}\ell_j=E_j-k_j+O(1),\qquad k_j=O(\log E_j).
$$
故 $(1-\rho)Y-O(1)\le E_j\le Y+O(\log Y)$。在 $m+1$ 个开区间 $(\theta_{h+1}Y,\theta_hY)$ 中至少有一个不含任何 $d_j$。写 $\delta=\theta_h$，把 $d_j\le\delta Y/C$ 叫短、$d_j\ge\delta Y$ 叫长。令 $I$ 为所有短行的 $i_j$ 和所有长行的 $E_j$ 的最小值。按定理给的公式取 $M_j$，得到
$$
 Q_j=10^I M_j-R_j,\qquad R_j=0\ (\text{短}),\quad R_j=10^{i_j}\ (\text{长}).
$$
因此 $I\ge (1-\rho-\delta/C)Y-O(1)$，$M_j\le X^{\rho+\delta/C+o(1)}$，$R_j\le X^{1-\delta+o(1)}$。每条行的二次性给 $F_j=2\sqrt2 Q_j e_j+e_j^2$，于是
$$
 2\sqrt2\,10^I\sum c_j M_j e_j
  =\sum c_j F_j+\sum c_j(2\sqrt2 R_j e_j-e_j^2).
$$
在 (1) 的前提下，右边绝对值 $\ll_m X^{1-\varepsilon}+X^{1-\delta+\kappa+o(1)}$。除以 $2\sqrt2\,10^I$ 得 $|\sum c_j M_j e_j|<X^{-\delta/2}$。

令 $w=\sum c_j M_jQ_j$，它是至多 $2m$ 个十进制幂的有系数和，各幂至多 $X^2$，各系数 $\le X^{\kappa+\rho+\delta/C+o(1)}$。所需的有限项稀疏分母引理为：固定 $s,\tau>0$，非零的 $w=\sum_{j\le s}b_j10^{n_j}$，若 $10^{n_j}\le X^2$、$|b_j|\le X^{\tau/(4(s+1))}$，则对大 $X$ 有 $\|\sqrt2w\|>X^{-\tau}$。取 $s=2m,\tau=\delta/2$，常数选择保证条件成立。因此 $w=0$，而 $\sum c_j M_jP_j$ 是绝对值小于一的整数，也等于零。这证明 (1)。该稀疏引理用 $2,5,\infty$ 处的子空间定理，在容纳无穷多反例的最小维有理子空间中取坐标；其乘积界为 $X^{-\tau+s\tau/(4(s+1))}$。[最小维选基的详细证明](prime-window-cross-scale-primes.md) · [Schlickewei 原文](https://www.numdam.org/item/CM_1992__82_3_245_0/)

**两行。** 若 (1) 有两项，两个等式强迫 $P_1/Q_1=P_2/Q_2$。既约性依次确定 $P,Q$，再由 $v_2(Q)=i$、$1+Q/10^i=10^d$ 及误差带确定整行。即对不同既约行，有 $|a\ell_1-b\ell_2|>X^{1-\varepsilon}$，其中 $X=\max(\ell_1,\ell_2)$。即使事先不指定较小范数的量级也成立。为此取权指数小于 $\min(\kappa,\rho/2)$，因为近关系已迫使较小范数 $\ge (X-X^{1-\varepsilon})X^{-\rho/2}>X^{1-\rho}$。特别地，充分大的实际素数在所有表中都只有一条原行。[另一种用平移范数得到的更大显式权范围](prime-window-cross-scale-primes.md)

**一个步长内任意固定项数的近关系。** 固定 $m$，同一个候选 $q$、同一尺度，取 $m$ 条相异行且全部绝对范数属于 $[X/4,X]$。对 $|c_j|\le 9$ 的非零整数系数组（含符号），必有 $|\sum c_j F_j|> X^{1-\varepsilon}$。本结论允许不同起点、不同终点以及很早的起点。证明可先去掉零系数。由于是同一尺度，有 $|E_j-E_l|=O(1)$。整数 $M_jQ_j$ 恰是 $10^{v_j}$ 乘一个与 10 互素的整数，长行的 $v_j=E_j+i_j-I$，短行的 $v_j=2i_j-I$。长行均有 $v_j\le 2Y-\delta Y-I+O(\log Y)$，短行均有 $v_j\ge 2Y-2\delta Y/C-I-O(\log Y)$，用到了此时所有 $E_j=Y+O(\log Y)$。所以两类的赋值互不相同。一类内部若有相同赋值，因 $i_j\equiv E_j\pmod q$ 得 $2E_j\equiv2E_l\pmod q$。大奇素数 $q$ 大于所有端点差，故 $E_j=E_l$，再由赋值相同得 $i_j=i_l$。这与行互异矛盾。唯一最小赋值项的系数绝对值在 $1$ 到 $9$ 之间，除出对应十进制幂后模 $10$ 即知 $\sum c_j M_jQ_j\ne0$，与 (1) 矛盾。[先前共同终点、允许无界项数的晚行定理](prime-window-norm-sums.md)

更一般地，同一个 $q$ 的各行令 $G=10^q-1$，(1) 的第二个等式可**先除 $G$ 再模 $G$**。短行的 $M_j$ 已含因子 $G$，长行的 $Q_j/G\equiv t_j10^{i_j}\pmod G$。令 $E_0$ 为最早终点，$E_j+i_j\equiv2E_j\pmod q$，消去公共十进制单位后必有
$$
     \sum_{\text{长行}} c_j t_j\,10^{2(E_j-E_0)}\equiv0\pmod G.             \tag{2}
$$
在同尺度、相当大小的范数中，端点差有界。此时若 $|c_j|\le10^{q/2}$，左边大小小于 $G$，(2) 是精确整数等式。此处 (1) 的系数条件仍须同时满足。它把原问题指定的公共因子直接加到多行的约束中。

**组平均所需的间距。** 固定 $0<\gamma<1/10$。每个 $q$ 的同端点、同号范数中，只计在本组没有另一行相距 $\le (10^E/N)N^{-\gamma}$ 的行。其组平均 $O(N^{9/10+\gamma})$，因为每个端点对应常数个长度 $O(10^E/N)$ 的范数区间，至多容纳 $O(N^\gamma)$ 个这样的孤立值，而有 $N$ 个端点、$r-1\asymp N^{1/10}$ 个标签。例如 $\gamma=1/20$ 给 $O(N^{19/20})$。余下的一对满足 $|e_j-e_l|\ll N^{-1-\gamma}$，这是由 $F_j=(2\sqrt2Q_j+e_j)e_j$ 和 $Q_j/10^E=1+O(10^{-q})$ 得出的。两起点相减便在**同一个** $q$ 的较短标签上产生精度更深的整数返回。上面排除的相对间距是 $X^{-\varepsilon}$，其中晚端点 $X\asymp10^E/N$；它小于组平均计数所需的 $N^{-\gamma}$。因而 (1) 及 (2) 仍未给全部素数行证明固定幂节省。

[截断线性化、两行消元与模公因子的 Lean 检验](Formal/DecimalBlocks/PrimeWindowTruncatedMoments.lean)

### 把剩余密度换成更短标签上的实际返回数

令 $P_q$ 为一个候选 $q$ 的全部真实素数行数，其组平均为 $P_q/(r-1)$。固定 $0<\gamma,\delta$ 且 $\gamma+\delta<1/10$。如果 $P_q\ge(r-1)N^{1-\delta}$，则对整数 $J=\lceil 100 N^{\delta+\gamma}\rceil$，有
$$
 \#\{(i,s):1\le s\le J,\ 0\le i<i+qs<N,\
       \|(10^{i+qs}-10^i)\sqrt2\|\le N^{-1-\gamma}\}
 \gg N^{1-\delta}.                                                       \tag{3}
$$
这些返回分别由两条同组、同终点的实际素数行作见证，可要求两条父行的误差同号。(3) 的组内归一化（除以 $J$）至少为 $\gg N^{1-2\delta-\gamma}$。其物理滞后至多 $O(qN^{\delta+\gamma})=o(H)$。新返回的最近分子不附加既约性或素性。

证明。每个端点按带符号误差 $e=P-\sqrt2Q$ 的值，把正负半区间各等分为 $\lceil N^\gamma\rceil$ 个小格。每格将父行按照标签 $t$ 排序，相邻的两个标签给一对实际行。全体端点合计，单是切成不同格而损失的对数至多 $2N\lceil N^\gamma\rceil=o(P_q)$。每格中所有相邻标签差之和至多 $r-1$，因此删除标签差超过 $J$ 的对，至多再损失 $2N\lceil N^\gamma\rceil(r-1)/J\le P_q/10$。留出的每对，其误差差至多 $N^{-1-\gamma}$，分母差恰好是两个源点的十进幂之差。固定一对源点后，第一个源点只有 $r-1$ 个可能的父行终点；对于已知父终点两条行都是唯一的。除去此重数，就得 (3)。这一归约保留了同一个指定的素数 $q$。例如 $\delta=\gamma=1/50$ 时，排除组平均 $\gg N^{47/50}$ 的这类有素数行作见证的深返回，便能排除原组平均 $\ge N^{49/50}$ 的情形；这里的隐常数要小于 (3) 产生的常数，证明相应的 $o(N^{47/50})$ 即足够。

### 真实同组范数的显式间距，允许项数随尺度增长

取 $q$ 的任意多个不同真实行，其端点落在 $[E_-,E_-+w]$，$w<q$。在标量逼近的密度一好尺度，取 $A$ 使全部尾部的最小分母满足 $2\log B_I(L)\ge L-A$（$0<L\le N$）。已发表的固定权版本可取 $A\ll_\epsilon Nk^{-1/3}(\log(2k))^{2/3+\epsilon}$；多权预印本版本为 $A\ll_\epsilon Nk^{-1/2}(\log(2k))^{1+\epsilon}$。可增大 $A$ 到相应量级以保证 $H=o(A)$。若 $E_-\ge 3A$，则对**任意项数**、不全为零的整系数 $|c_j|<100$，有
$$
   \left|\sum_j c_j\ell_j\right|\ge 10^{E_- - A - O(H)}.             \tag{4}
$$
特别地，同一组可以在长度接近 $q$ 的整段终点中比较不同素数的子集和。此式在好尺度给出显式的间距误差；原先的任意项数结论使用共同终点。[标量的显式加法误差](prime-window-additive-precision.md) · [共同终点的任意项数估计](prime-window-norm-sums.md)

证明。将行符号吸收进非零系数，令 $I$ 为最早起点。同一个 $i$ 只能对应唯一一行，因为 $E\equiv i\pmod q$ 且端点窗宽 $w<q$。故 $C=\sum |c_j|\le 99(H+w+1)$，$u_j=Q_j/10^I$ 为整数。最早行的 $u_j$ 与 10 互素，其余均被 10 整除。由模 $100$ 可知 $U=\sum c_j u_j^2\ne0$，且 $|U|\le C10^{2(H+w)}$。取 $V=\sum c_j u_j P_j$。在精度 $L=2\log|U|+A+1\le N$ 处，下界排除了分数 $V/U$，故 $|V-\sqrt2\,10^IU|>10^{-A-1}/|U|$。精确展开为
$$
 \sum c_j F_j=2\sqrt2\,10^I(V-\sqrt2\,10^I U)+\sum c_je_j^2 .
$$
最后的误差至多 $C/N^2$，而 $I\ge E_--H$，故得 (4)。若系数所对应的绝对范数是合数，论证同样成立。对真实素数计数所需的相对间距是 $N^{-\gamma}$，这仍要求把 (4) 的对数损失从 $A+O(H)$ 压到 $O(k)$，或证明许多行无法同时进入这些间隔。
