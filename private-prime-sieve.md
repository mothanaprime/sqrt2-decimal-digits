# 完全既约的素范数与分母的十进制导子

设 $K=\mathbb Q(\sqrt2)$，$\mathcal O=\mathbb Z[\sqrt2]$，$\eta=3+2\sqrt2$。固定 $d=qt\ge1$，记 $U=10^d-1$、$Q_i=10^iU$。如果完全既约的孤立命中的有号范数是 $F$，精确等式为 $F=p^2-2Q_i^2$。先将右边的第二个坐标放宽为 $Q_iY$。这个改动保留了完整导子和有号范数，也可以保留第二坐标在 2 和 5 处的精确赋值。

## 主型表示在哪一层稳定

**定理。** 令 $a$ 为 $\eta$ 在 $(\mathcal O/U\mathcal O)^\times/(\mathbb Z/U\mathbb Z)^\times$ 中的阶，置 $s=1+\max(v_2(a),v_5(a))$。则 $s=O(d)$。对任意 $i\ge s$ 以及 $(F,10U)=1$ 的有号整数，
$$
\begin{aligned}
\exists A,B\in\mathbb Z:\ F=A^2-2Q_s^2 B^2
\quad\Longleftrightarrow\quad
\exists A',Y\in\mathbb Z:\ F={A'}^2-2Q_i^2 Y^2,\ (Y,10)=1 .
\end{aligned}
$$
由左往右所取的点同左边的解在一个范数 1 单位轨道中；若 $(A,Q_s B)=1$，也有 $(A',Q_iY)=1$。正负号均保留。

**证明。** 商群的基数至多为 $U^2$，所以 $v_2(a),v_5(a)\le2\log_2 U$。写 $\eta^n=c_n+b_n\sqrt2$。已有 Pell 估值给出 $v_2(b_n)=1+v_2(n)$，当 $3\mid n$ 时还有 $v_5(b_n)=1+v_5(n)$。若 $j\ge s$，取
$$T_j=\operatorname{lcm}(a,2^{j-1},3\cdot5^{j-1}).$$
有 $a\mid T_j$、$3\mid T_j$、$v_2(T_j)=v_5(T_j)=j-1$。由于 $U$ 与 10 互素，$\eta^{T_j}=c+Q_j v\sqrt2$，其中 $(v,10)=1$。范数为 1 保证 $(c,10)=1$。此处的 Pell 赋值和种子已在项目中建立。[二、五进 Pell 估值](prime-stride-arithmetic.md)

现取 $f=Q_j$，$z=A+fW\sqrt2$，$u=c+fv\sqrt2=\eta^{T_j}$。因 $F$ 与 10 互素，$(A,10)=1$。将 $zu^n$ 的第二坐标除以 $f$，得到整数 $W_n$。二项式展开给出
$$ W_n\equiv c^{n-1}(cW+nAv)\pmod {10}\qquad(n\ge1). $$
$n$ 遍历 $1,\ldots,10$，括号遍历全部十个剩余类。令括号为零便把导子提升一位，到达目标层以后令括号为一便同时得到 $(W_n,10)=1$。反向蕴涵由 $Q_s\mid Q_i$ 立即得到。单位乘法在整数坐标上由行列式为 1 的整矩阵实现，故保持两坐标的最大公因数。这也证明了原始性声明。

上式还给出有效算法。起始时求一次 $u=\eta^{T_s}$ 即可；每升一位把 $u$ 换成 $u^{10}$。若 $10\mid f$ 且 $u=c+fv\sqrt2$，则 $u^{10}$ 的第二坐标除以 $10f$ 后模 10 等于 $c^9v$。该数亦为单位，因此每一层均可沿用上述十个幂。

## 孤立命中大小区间中的真实素数

**推论。** 令 $N=10^k$。沿 $i/(d+k)\to\infty$ 的任意序列，置 $X=Q_i/N$。给定固定常数 $0<C_1<C_2$ 和符号 $\sigma\in\{-1,1\}$，在 $[C_1X,C_2X]$ 内至少有 $X^{1-o(1)}$ 个不同的有理素数 $P$ 满足
$$
 \sigma P=A^2-2Q_i^2Y^2,\qquad (A,Q_iY)=1,\quad (Y,10)=1.
$$
常数对每个组内的 $d$ 均适用。因而即使各行要求使用不同素数，在 $i/(d+k)\to\infty$ 一致成立、$X$ 比 $N$ 的任意固定幂还大的晚段，对多项式个候选行仍可逐行选择不同的替代素数。

**证明。** 记 $M=Q_s$；稳定性给出 $\log M=O(d)$。取 $K$ 的窄射线类群，有限模为 $M\mathcal O$，并计入两个实嵌入。对于正号取单位类，对于负号取主理想 $(1+M\sqrt2)$ 所在的射线类。该理想与模互素。所选类中的质理想 $\mathfrak p$ 是主理想：其生成元可取成 $\gamma\equiv1\pmod {M\mathcal O}$，且两个实嵌入符号的乘积为 $\sigma$。这是因为 $\mathfrak p/(1+M\sqrt2)$ 在负号情形有一个全正、局部同余于 1 的生成元，正号情形直接使用单位类即可。

用 Thorner–Zaman 定理 1.4 于该射线类域在 $K$ 上的扩张。基域 $K$ 固定，类数为 $O_K(M^2)$，所需 Hecke 特征的最大有限导子范数至多 $M^2$。由 $\log M=o(\log X)$，两端点的相对误差均为 $o(1)$。为核查可能的例外零点，记主项（未除类数）为 $J(x)=\operatorname{Li}(x)-\vartheta\operatorname{Li}(x^\beta)$。在最不利的 $\vartheta=1$ 时，$J'(x)=(1-x^{\beta-1})/\log x$，且 $J(x)\asymp x(1-x^{\beta-1})/\log x$，后者由 $J(x)=\int_{x^\beta}^{x}dt/\log t$ 和 $\beta\ge1/2$ 得到。在固定比率区间上 $J$ 的增量与端点 $J$ 同阶。其他两种 $\vartheta$ 同样成立。例外实特征若存在，非平凡时对应于 $K$ 的至多二次扩张 $E$，该实零点也是 $\zeta_E$ 的零点，而 $[E:\mathbb Q]\le4$，由导子判别式公式 $|D_E|\ll_K M^2$。固定次数下 Stark 的界（见同文式 (1.4)）给出 $1-\beta\gg_K M^{-O(1)}$。平凡特征只有固定的 $\zeta_K$ 需要考虑。因此区间中的该类质理想有 $X^{1-o(1)}$ 个。至多 $O(\sqrt X)$ 个来自剩余度 2 的有理素数，每个剩余度 1 的有理素数至多给两个质理想。对所得的 $P=|N_{K/\mathbb Q}(\gamma)|$，由前一定理将导子从 $M$ 提到 $Q_i$。由于 $P$ 是素数，两个坐标自动互素。[Thorner–Zaman，定理 1.4 与式 (1.4)](https://arxiv.org/pdf/1803.02823#page=3)

## 实际行中仍需控制的量

对真实素数命中，$Y=1$，并且 $A$ 是 $\sqrt2Q_i$ 的最近整数。对既定的有号素数范数 $\sigma P$，选择实嵌入为正且平衡的生成元 $\gamma$，使 $\sqrt P\le\gamma<\eta\sqrt P$。每个素理想和指定符号只需一个代表。若 $\alpha=p+Q_i\sqrt2=\gamma\eta^m$ 形成内点孤立命中，则 $P\asymp Q_i/N$、$\alpha\asymp Q_i$，故
$$
  m=\frac{\log(Q_i N)}{2\log\eta}+O(1).
$$
对给定行只剩有界多个可能的整数 $m$。另一方面，若 $\gamma\eta^{m_1}$ 与 $\gamma\eta^{m_2}$ 的第二坐标都被 $Q_i$ 整除，且 $P$ 与 $Q_i$ 互素，两者在模 $Q_i$ 的射影单位群中均为标量，所以 $\eta^{m_2-m_1}$ 亦为标量。由上面的估值、以及 $3\nmid n$ 时 $5\nmid b_n$，相差的指数必为 $T_i$ 的倍数。而 $T_i\ge3\cdot10^{i-1}$。这把精确坐标问题化为一个具体的必要条件：为不同素范数取平衡生成元后，它们模 $Q_i$ 的离散对数要落在上述由 $(i,d,k)$ 给定的有界整数窗口。导子稳定只说明某个余类存在；此窗口的命中率尚无上界。以上推论没有给出真实命中的组内平均幂次节省。

[Lean 文件](Formal/DecimalBlocks/PrivatePrimeSieve.lean) 检验了单位乘法的归一化下一位公式、可选零与可逆数字、十分次幂的精确层递推，以及从给定初始层到任意十进制高层保持轨道的归纳。初始层 $T_s$ 的倍数选择、射线类素理想计数和窗口的高度估计用上面的书面证明。
