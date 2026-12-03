# 任意次数实代数无理数的整数范数值也排除近等差

固定次数 $n\ge2$ 的实代数无理数 $\alpha$，取它的整系数本原最小多项式 $f$。把原表中的 $\sqrt2$ 换成 $\alpha$，其余参数、素数步长、既约性及内点误差带保持：$Q=10^E-10^i$、$d=E-i=qt$、$1/(10N)\le |P-\alpha Q|<1/N$。令
$$
    F=Q^n f(P/Q)\in\mathbb Z,\qquad \ell=|F|.
$$
若 $f$ 的首项系数是 $a_n$，则 $F=a_n\operatorname{Norm}_{\mathbb Q(\alpha)/\mathbb Q}(P-\alpha Q)$。$f(T)=T^2-2$ 恢复原 Pell 范数。

**定理。** 固定 $0<\varepsilon<1/4$。存在 $\kappa=\kappa(n,\varepsilon)>0$，使任意两条不同的完全既约内点行满足
$$ |a\ell_1-b\ell_2|>X^{1-\varepsilon}\quad
   (X=\max(\ell_1,\ell_2)\text{ 充分大},\ 1\le a,b\le X^\kappa).
$$
任意三条不同的完全既约内点行还满足
$$ |\ell_1+\ell_2-2\ell_3|>X^{1-\varepsilon},\qquad X=\max_j\ell_j,        \tag{1}$$
同样对充分大 $X$ 成立。阈值可依赖 $\alpha,\varepsilon$。两结论允许合数、不同尺度和不同步长。它们并未断言有无穷多素数实际出现。

**高次线性化。** 记 $p=n-1\ge1$、$e=P-\alpha Q$。根是单根，所以
$$
 F=f'(\alpha)Q^p e+O_f(Q^{p-1}e^2),\qquad \log_{10}\ell=pE-k+O_f(1).      \tag{2}
$$
第一式来自在 $\alpha$ 处的有限 Taylor 展开，$|e|\le1,Q\ge1$；第二式使用内点误差上下界及 $Q\asymp10^E$。原参数给 $k=O(\log E)$ 及 $d\gg E^{2/5}$。令 $Y=(\log_{10}X)/p$。

固定 $m$。与[二次的共同截断](prime-window-truncated-moments.md)相同，先在 $X^{1-\rho}\le\ell_j\le X$ 的范围工作。取 $C=1000n(m+1)$、$\theta_h=(\varepsilon/4) C^{-h}$、$\kappa_0=\rho=\theta_{m+1}/(100n C)$。在 $m+1$ 个开区间中找一个不含任何 $d_j/Y$ 的 $(\delta/C,\delta)$。短行 $d_j\le\delta Y/C$ 使用全部 $Q_j$，长行 $d_j\ge\delta Y$ 使用首项 $10^{E_j}$；令 $I$ 为这些整数的显然公共十进制因子指数，即短行的最小 $i_j$ 与长行的最小 $E_j$ 合起来取最小。写 $10^I M_j=Q_j+R_j$，短行 $R_j=0$，长行 $R_j=10^{i_j}$。有
$$
 I\ge (1-\rho-\delta/C)Y-O_f(1),\quad M_j\le10^{(\rho+\delta/C+o(1))Y},
 \quad R_j\le10^{(1-\delta+o(1))Y}.
$$

若 $|c_j|\le X^{\kappa_0}$ 且 $|\sum c_j F_j|\le X^{1-\varepsilon}$，由 (2) 及 $|(10^I M_j)^p-Q_j^p|\le pR_j(10^I M_j)^{p-1}$ 得
$$
 \left|\sum c_j M_j^p e_j\right|
 \ll_f 10^{-pI}\bigl(X^{1-\varepsilon}
      + 10^{(p-\delta+p\kappa_0+o(1))Y}\bigr)< 10^{-\delta Y/2}.
$$
此处 $O_f(Q_j^{p-1}e_j^2)$ 计入括号的第二项。令 $X_*=10^Y$。整数 $w=\sum c_j M_j^p Q_j$ 有至多 $2m$ 个十进幂项，其系数至多 $X_*^{p(\kappa_0+\rho+\delta/C)+o(1)}$。按 $C$ 的选择，该指数小于 $(\delta/2)/(4(2m+1))$，各幂不超过 $X_*^2$。对实代数无理数 $\alpha$ 使用[固定项数的稀疏分母引理](prime-window-cross-scale-primes.md)，得
$$
                      \sum c_j M_j^p Q_j=\sum c_j M_j^p P_j=0.               \tag{3}
$$
这给出任意固定项数、所有次数的整数消元。对同一个 $q$，先约去 $G=10^q-1$ 再模 $G$，与二次情形一样，短行系数消失，在 $E_0=\min E_j$ 处得到 $\sum_{\rm 长行}c_jt_j10^{n(E_j-E_0)}\equiv0\pmod G$。因为长行的指数为 $pE_j+i_j\equiv nE_j\pmod q$，该公式保留了公步长的全部因子。[多处子空间定理](https://www.numdam.org/item/CM_1992__82_3_245_0/)

两行时，(3) 迫使两行分数相同；既约性、误差带与滞后分解的唯一性确定同一行。取 $\kappa<\min(\rho/2,\kappa_0)$，如果加权近关系成立，小的范数必大于 $X^{1-\rho}$，因此两行结论无需附加大小比限制。

**三项中心的判别。** 在 (1) 的反面，$\ell_3\ge X/3$。用 $m=3$ 的 $\rho$；若某外项小于 $X^{1-\rho}$，其余两项的加权差 $\le X^{1-\varepsilon}+X^{1-\rho}<X^{1-\rho/2}$，与二行结论矛盾。否则按 (3) 把符号吸收进 $|c_1|=|c_2|=1,|c_3|=2$。令 $h_j=1$ 对应短行、$0$ 对应长行，可得精确整数等式
$$
          \sum c_j (10^{E_j}-h_j10^{i_j})^p(10^{E_j}-10^{i_j})=0.
$$
与 $\sum c_j10^{nE_j}$ 的差为 $O_n(\sum 10^{nE_j-d_j})=o(10^{nE_3})$，因为 $E_3=Y+O_f(\log Y)$、全部 $E_j\le Y+O_f(\log Y)$ 且 $d_j\gg Y^{2/5}$。$E_j<E_3$ 的首项合计绝对值至多 $2\cdot10^{n(E_3-1)}$。故 $E_j\ge E_3$ 的首项和是绝对值严格小于 $10^{nE_3}$ 的 $10^{nE_3}$ 倍数，必须为零。除出该公因子再模 $10^n$，可知 $E_j=E_3$ 处的系数之和精确为零，因其绝对值至多 $4<10^n$。权重 2 的中项需要两个外项才能抵消，故三个端点相同。

令公共端点为 $E$，此时各 $i_j$ 不同。在 $M_j^p Q_j$ 中，恰能除出的十进制幂指数是
$$
 v_j= pE+i_j-pI \quad(\text{长}),\qquad v_j= n i_j-pI\quad(\text{短}).
$$
除出后剩余因子与 10 互素。每类内的 $v_j$ 互异，且最大长行赋值 $\le nE-\delta Y-pI$，最小短行赋值 $\ge nE-n\delta Y/C-pI$。因 $C>n$，最低次只有一项；其系数绝对值是 1 或 2，不能被 10 整除。这与 (3) 冲突。

本证明的共同输入是简单代数根、十进幂差分母、内点误差带及子空间定理。Pell 单位群仍负责原项目中实际指数的平衡表示与同余解码。对一般代数数的十进制正词熵、指定数字串的无穷次出现以及原表的素数行总数，以上消元均没有给出结论。[二次的三项证明](prime-window-global-progressions.md) · [Taylor 展开的 Lean 核验](Formal/DecimalBlocks/PrimeWindowAlgebraicNormSeparation.lean)
