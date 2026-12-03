# 真实 Pell 单位指数与有限域隐式曲线的交点

设 $N=10^k$，$H=\lfloor\sqrt N\rfloor$，$r=\lfloor N^{1/10}\rfloor$，取任一素数 $H/(2r)<q\le H/r$。固定滞后 $d=qt$。每个原始内窗行有唯一的平衡单位指数
\[
 m_i=\left\lfloor\frac{\log ((p_i+\sqrt2 Q_i)/|p_i-\sqrt2Q_i|)}{2\log\eta}\right\rfloor,
 \quad Q_i=10^i(10^d-1),\quad \eta=3+2\sqrt2 .
\]
由 $1/(10N)\le|p_i-\sqrt2Q_i|<1/N$ 得 $|m_i-\lambda(i+d+k)|\le C$，其中 $\lambda=\log 10/(2\log\eta)$、$C$ 是绝对常数。若 $\lambda=T/D$ 且 $D>0$，则 $10^D=\eta^{2T}$，两边的域范数不等，故 $\lambda$ 无理。以下把 $i,m_i$ 分别约化到 $\mathbb F_q$。判定命中时不再要求范数为素数，因此所有界都涵盖素数范数的内窗行。[原行、内窗和平衡指数](prime-window-decimal-quotient-order.md)

**定理。** 将起点区间 $[0,N)$ 切成至多 $\lceil N/q\rceil$ 个长度至多 $q$ 的连续整数块。对每个块和每个滞后，可观察全部原行之后，自选一个总次数至多 $s$ 的非零多项式 $F\in\mathbb F_q[X,Y]$。计数仅包含满足 $F(i,m_i)=0$ 的行。以下逐滞后与逐 $q$ 组平均的上界一致，次数 $s\ge1$ 也可增长。

1. 对任意固定等差数列 $k\equiv a\bmod M$，存在同时适用于所有候选 $q$ 的无穷多个 $k$，计数为 $O_M(sN/\sqrt q)$。特别可取 $a=12429,M=48048$，与[三个间隙分支同时改进的子列](prime-window-gap-graph.md) 兼容。
2. 对每个充分大的 $k$、每个候选 $q$，存在只依赖 $q,\lambda$ 的斜率 $v_q\in\mathbb F_q$。如果各块所选曲线均不含斜率 $v_q$ 的直线分量，计数为 $O(sN/\sqrt q)$。例如，任何次数至少二的不可约曲线都满足此条件。对于任意曲线，把斜率 $v_q$ 的线性分量删除，落在其余分量的行仍满足此界。
3. 不限制曲线分量时，每个充分大的 $k$ 和候选 $q$ 都有 $O(sNq^{-1/(\kappa+1)})$ 界，其中 $\kappa\ge1$ 是两个固定代数数对数的有效逼近指数，满足 $\|D\lambda\|\gg D^{-\kappa}$。常数仅依赖固定底数与内窗。

单块的平方根界为 $O(s\sqrt q)$。若另行划为 $J$ 个任意长度至多 $q$ 的子区间，允许在每个子区间重新选曲线，相加得到 $O(sJ\sqrt q)$。在上述每块内只数一部分点，或在每块限定一个后选的更短区间，都不增加上界。对零次非零多项式，交点数为零。

## 整数层及其平行分量

一般地，令 $0\le n<L\le q$、$|m_n-(\lambda n+b)|\le C$，每个 $n$ 至多选一个整数 $m_n$。$b$ 为任意实数，$m_n$ 的选择不受其他限制。固定既约分数 $T/D$，$1\le D<q$，记 $\Delta=|D\lambda-T|$。整数
\[
                     j_n=Dm_n-Tn
\]
都满足 $|j_n-Db|\le CD+L\Delta$，因此至多有 $U=\lfloor 2(CD+L\Delta)\rfloor+1$ 个整数层。若 $2(CD+L\Delta)<q$，不同整数层对应不同模 $q$ 剩余类。实际块从 $i=I$ 开始时取 $n=i-I,b=\lambda(I+d+k)$，并用 $F(I+X,Y)$，总次数保持。

在 $\mathbb F_q$ 上作可逆仿射代换
\[
              P(X,Z)=F\bigl(I+X,D^{-1}(Z+TX)\bigr).
\]
对一般序列、横坐标已写成 $n$ 时取 $I=0$。若 $P(X,j)$ 作为 $X$ 的多项式非零，则这一层至多有 $s$ 个时间，因为 $n\in[0,q)$ 约化后互异。若 $P(X,j)=0$ 作为多项式恒等成立，则 $Z-j$ 整除 $P$。这样的 $j$ 最多 $s$ 个，也可从 $P$ 的一个非零 $X$ 系数多项式得到同一上界。其整数层唯一，同一层两个时间之差满足 $D(m_n-m_{n'})=T(n-n')$，故 $D\mid n-n'$。这一层至多容纳 $1+\lfloor(L-1)/D\rfloor$ 行。所得单块不等式为
\[
 \#\{n:F(I+n,m_n)=0\}
 \le sU+e\bigl(1+\lfloor(L-1)/D\rfloor\bigr),                 \tag{1}
\]
其中 $e\le s$ 为出现的平行线分量数。此处“分量”指多项式意义的整除，即使 $s\ge q$ 也可使用 (1)。有限域交点部分只用一元非零多项式的根数界。

## 尺度选择与射影例外

- 取无穷多个既约分数 $T/D$ 满足 $D\to\infty,\ |D\lambda-T|<1/D$。可取连分数收敛分数，直接用抽屉原理也能得到。对每个 $D$，在指定等差数列上取最小的 $k$ 使 $10^{2k/5}\ge D^2$。于是 $D^2\le10^{2k/5}<10^{2M/5}D^2$，所有候选 $q$ 同时满足 $D\asymp_M\sqrt q$。所得不同 $k$ 有无穷多个。式 (1) 两项都为 $O_M(s\sqrt q)$。
- 对任意充分大的 $q$，令 $R=\lfloor\sqrt q\rfloor$，将 $0,\lambda,\dots,R\lambda$ 的小数部分放入 $R$ 个等长区间。取差并约分，得 $1\le D\le R$、$|D\lambda-T|\le1/R$。于是一律有 $U\ll\sqrt q$。取 $v_q=T/D\bmod q$，当 $e=0$ 时式 (1) 即给第二条。对一般 $F$，去掉与此方向平行的各个线性因子后，多项式的次数只会减小。
- Matveev 的定理用于非零线性形式 $D\log10-2T\log\eta$，$T\ll D$，给定固定的 $\kappa\ge1,c>0$ 使 $|D\lambda-T|\ge cD^{-\kappa}$。改取 $R=\lfloor q^{\kappa/(\kappa+1)}\rfloor$，同一抽屉原理给 $R^{1/\kappa}\ll D\le R$。式 (1) 中 $D+q/R+q/D\ll q^{\kappa/(\kappa+1)}$；层区间长度也最终小于 $q$。按块相加得到第三条。[Matveev 原文](https://www.mathnet.ru/eng/im314)

## 各尺度的最优行数与平行方向

取两个相邻的连分数收敛分母 $D=D_j\le\sqrt q<D'=D_{j+1}$，令 $T/D$ 为对应的收敛分数，定义
\[
                    M_q=\min(q/D,D').
\]
这里 $M_q\ge\sqrt q$。令 $\Delta=|D\lambda-T|$，连分数余项公式给 $(D'+D)^{-1}<\Delta<1/D'$。例如用完全商 $a_{j+1}+\theta$、$0<\theta<1$ 写出 $\Delta=1/(D'+\theta D)$ 即可。由此式 (1) 中的 $U\ll_C 1+D+q/D'\ll_C q/M_q$。[Prasad 与 Prasad，余项公式 (iv)](https://doi.org/10.1017/S0013091500009810)

同一整数层上，取最早与最晚的点，它们之差为 $(uD,uT)$，其中 $u\ge0$ 为整数。两个实条带误差之差的绝对值恰等于 $u\Delta$，故 $u\le 2C/\Delta$。每个平行分量的点数至多 $1+\min(q/D,2C/\Delta)\ll_C M_q$。因此对任意曲线、任意充分大的素数 $q$，单块的界可以写得更精确。若出现 $e$ 个平行分量，则
\[
          \#\{n:F(I+n,m_n)=0\}\ll_C s\,q/M_q+ e\, M_q .              \tag{2}
\]
其中 $e$ 沿模 $q$ 斜率 $T/D$ 计算。在 $M_q\gg\sqrt q$ 的尺度，无此方向分量的每块上界比 $s\sqrt q$ 相应减小。Matveev 的不等式等价地给出 $D'\ll D^\kappa$，从而 $M_q\ll q^{\kappa/(\kappa+1)}$；这也推出上述不限制分量的全尺度界。

(2) 给出了后选任意度数曲线在一般条带模型中的最优数量级。在 $0\le n<q$ 每个时刻取一个整数 $m_n$ 满足条带条件，例如取最近整数、$C=1/2$。这 $q$ 个点全部落在 $O_C(q/M_q)$ 条平行线上。选择其中最密的至多 $s$ 条，至少覆盖 $\gg_C\min(q,sM_q)$ 个点；对应线性因子的乘积是许可的后选多项式。另一方面，(2) 与 $M_q\ge\sqrt q$ 总给出 $O_C(\min(q,sM_q))$ 个点。上下界适用于任意这样的完整条带图，常数独立于 $q,s$。

特别地，在任意无理斜率的一般条带模型中，每个素数 $q$、每个后选直线都有一致的 $O_C(\sqrt q)$ 界，当且仅当连分数的部分商有界。部分商有界等价于 $D'\ll D$，这时 $M_q\asymp\sqrt q$。若存在 $D'/D\to\infty$，由 Bertrand 定理选择 $DD'<q<2DD'$，就有 $M_q/\sqrt q\asymp\sqrt{D'/D}\to\infty$。对本项目的候选区间，也可仿照第一条在任何固定等差类上取最小 $k$ 使 $10^{2k/5}\ge DD'$，使该子列的**所有**候选 $q\asymp_M DD'$ 同时出现同样现象。这里的下界使用满图，实际 $\sqrt2$ 的内窗只选取其中的一部分起点。

## 双投影中二次型的进一步幂次节省

两条相邻连分数的投影给出了一个整数矩形。仍取 $T/D,T'/D'$ 如上。写 $B=q/M_q$。第一个坐标 $u=Dm-Tn$ 的取值区间长度为 $O_C(B)$。选择第二个收敛分数 $V/E$ 如下。

- 若 $q/D\le D'$，取 $T/D$ 的前一个收敛分数。由于 $E\le D$ 且 $|E\lambda-V|<1/D$，第二个坐标 $v=Em-Vn$ 的区间长度为 $O_C(E+q/D)=O_C(M_q)$。
- 若 $D'<q/D$，取 $V/E=T'/D'$。此时 $|E\lambda-V|<1/D'$，故第二坐标的区间长度为 $O_C(D'+q/D')=O_C(M_q)$。

两个坐标的整数线性变换的行列式 $DV-ET=\pm1$，在 $\mathbb F_q$ 上也可逆。一个块内各时间模 $q$ 互异，所以逐行映入矩形后仍互异。实截距 $b$ 只改变矩形的位置。

固定一个整数齐次二元二次型 $Q(U,V)$，其判别式非零。允许每块、每个滞后事后任取 $a,b_0\in\mathbb F_q,c\in\mathbb F_q^\times$，仅计数满足
\[
                        Q(u-a,v-b_0)=c\pmod q
\]
的行。例如可选 $Q(U,V)=UV$ 或 $Q(U,V)=U^2-2V^2$。形状 $Q$ 固定；这里的二次型施加在两个指数投影上。对充分大的 $q\nmid2\operatorname{disc}Q$，齐次化后的三元二次型非退化，故此曲线绝对不可约。Zumalacárregui 的定理 1 给出任一边长 $W$ 的方块中的点数 $\ll_Q W^{o(1)}(1+W^{4/3}q^{-1/3})$，对方块位置和非零水平 $c$ 一致。双曲线 $UV=c$ 时也是 Cilleruelo–Garaev 定理 1 的直接情形。[Zumalacárregui 定理 1](https://arxiv.org/pdf/1012.3569#page=1) · [Cilleruelo–Garaev 定理 1](https://arxiv.org/pdf/1007.1526#page=2)

把上述矩形切成 $O_C(M_q/B)$ 个边长 $O_C(B)$ 的方块（取整数上整，$B\ge1$）。既有二次曲线的 $O_C(B)$ 投影上界，又有
\[
 \#\text{命中}\ \ll_{C,Q}\ q^{o(1)}
  (M_q/B)(1+B^{4/3}q^{-1/3})
  =q^{o(1)}(M_q^2/q+M_q^{2/3}).
\]
当 $M_q\le q^{3/5}$ 用后一式，反之用 $B=q/M_q$。因此在**所有充分大尺度、每个候选素数**上，每块至多 $q^{2/5+o(1)}$ 个，逐滞后以及组平均至多 $Nq^{-3/5+o(1)}$。在前述等差类内选出的共同子列，某个收敛分母与 $\sqrt q$ 只差固定倍数，因而 $M_q\asymp_M\sqrt q$（该分母小于或等于 $\sqrt q$ 时用 $q/D_j$，大于时用 $D_{j+1}$）。此时每块至多 $q^{1/3+o(1)}$ 个，逐滞后以及组平均至多 $Nq^{-2/3+o(1)}$。这两个加强使用了固定的二次型，不能据此对每块任意改变二次型系数。

[原来的预测图论证](unit-window-agreement.md) 在实有理多项式图上计算精确整数投影的纤维，[共同指数的直线计数](unit-window-common.md) 处理仿射关系。这里的曲线可以在有限域上隐式给出、随滞后与块而变化，含平行直线分量时仍可逐层计数。对实际 $\sqrt2$，本定理估计落在所选曲线上的原行，覆盖全部原行所需的次数仍未受控。

Lean 检验了实条带投影宽度、短整数区间中约化的唯一性、双投影坐标的可逆性、既约分母的同余间隔、同层误差漂移及层容量，以及在任意域上一般分量和例外分量相加的有限入射界。连分数、尺度选择、Matveev 和二次型小方块定理保留为上述书面证明。[Lean 模块](Formal/DecimalBlocks/PrimeWindowBeattyCurves.lean)
