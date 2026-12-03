# 部分商有界、绝对正规与短弧计数

存在一个超越数 $x\in(0,1)$，其连分数部分商全部有界，在每个整数进制下都正规，同时对每个充分大的 $k$ 有

$$
 C_k(x)\gg 10^{2k}/k^2,\qquad
 C_k(x)=\#\{0\le i,j<10^k:\|(10^i-10^j)x\|<2\,10^{-k}\}.
$$

因此，即使可以同时使用绝对正规性与 $\inf_{q\ge1}q\|qx\|>0$，也无法推出题目中的任何固定幂次节省。对 $\sqrt2$ 的途径需要用到这两种性质以外的信息。这一构造所用的外部结果是 Kaufman 证明的有界部分商集合上的 Fourier 衰减。下面的强制零段和正规性论证给出对该结果的一个应用。[Kaufman 原论文](https://doi.org/10.1112/S0025579300010147) · [Queffélec–Ramaré 的推广](https://doi.org/10.5169/seals-66692)

## 在同一个有界部分商集合内加上零段

在圆周上取概率测度 $\nu$，其支集包含于某个固定的有界部分商紧集 $F_A\subset (0,1)$，且
$\lvert\widehat\nu(t)\rvert\ll(1+|t|)^{-\sigma}$ 对某个固定 $\sigma>0$ 和一切整数 $t$ 成立。取
$$
 a_j=10^j,\quad L_j=\lfloor a_j/j\rfloor,\quad q_j=10^{a_j},\quad D_j=10^{-L_j}.
$$
想要第 $a_j+1$ 至第 $a_j+L_j$ 个十进制位都是零，即要求 $\{q_jx\}<D_j$。固定一个非负光滑函数 $\psi$，支集紧含于 $(0,1)$，积分为 1。令
$$
 g_D(y)=D^{-1}\sum_{v\in\mathbb Z}\psi((y-v)/D),\qquad
 W_j(x)=\prod_{\ell=J}^j g_{D_\ell}(q_\ell x),\qquad W_{J-1}=1.
$$
这里 $J$ 足够大。每乘一个因子就在支集上强制一段零。需要证明乘积测度 $\mu_j=W_j\nu$ 在极限中仍有正质量。

记 $A(f)=\sum_s|\widehat f(s)|$、$B(f)=\sum_s|s\,\widehat f(s)|$。由 $\widehat g_D(r)=\widehat\psi(Dr)$ 及快速衰减，
$$
 A(g_D(q\,\cdot))\le C/D,\qquad B(g_D(q\,\cdot))\le Cq/D^2.
$$
频率卷积给出 $A(fg)\le A(f)A(g)$ 和 $B(fg)\le B(f)A(g)+A(f)B(g)$。于是对某个固定 $K>0$，记 $b_j=K a_j/j$，有
$$
 A(W_j)\le10^{b_j},\qquad B(W_j)\le10^{a_j+b_j}.
$$
事实上，在乘积 $C^{j}\prod_{\ell=J}^j D_\ell^{-1}$ 之外，估计 $B$ 只需再乘上 $\sum_{\ell=J}^j q_\ell/D_\ell$。利用 $\sum_{\ell=J}^j L_\ell=O(a_j/j)$ 即得两式。对 $t\ne0$，将 $\widehat{W_j\nu}(t)=\sum_s\widehat W_j(s)\widehat\nu(t-s)$ 在 $|s|=|t|/2$ 分开，有
$$
 |\widehat{\mu_j}(t)|\ll 10^{b_j}|t|^{-\sigma}+10^{a_j+b_j}/|t|. \tag{1}
$$

若 $|t|\le q_j/2$，新因子的常数 Fourier 系数为 1，其他采样点 $t-rq_j$ 的绝对值至少为 $q_j/2$。将 (1) 应用于 $\mu_{j-1}$ 并求和，得到
$$
 |\widehat{\mu_j}(t)-\widehat{\mu_{j-1}}(t)|
 \ll 10^{L_j}\left(10^{b_{j-1}}q_j^{-\sigma}
            +10^{a_{j-1}+b_{j-1}}/q_j\right)\le 10^{-c a_j} \tag{2}
$$
其中 $c>0$ 固定。首步直接用 $\nu$ 的衰减。末个不等式来自 $a_{j-1}=a_j/10$、$b_{j-1}+L_j=o(a_j)$，增大 $J$ 即可。(2) 在 $t=0$ 的级数和小于 $1/2$，所以质量始终介于 $1/2$ 和 $3/2$。每个固定 Fourier 系数收敛，圆周上三角多项式的一致稠密性给出有限正测度 $\mu_j$ 弱收敛到 $\mu$。所有后续测度都支撑在先前要求的闭集 $\{x:q_\ell x\bmod1\in D_\ell\,\mathrm{supp}(\psi)\}$ 上。因此极限保留所有零段，并且仍支撑在 $F_A$ 上。

## 这个限制仍允许所有进制正规

在整数频率 $t$ 满足
$$
 a_j+3b_j\le\log_{10}|t|\le a_{j+1}-1
$$
时，(1) 中第二项至多 $10^{-2b_j}$，第一项对充分大 $j$ 至多 $10^{-\sigma a_j/2}$。以后各步都适用 (2)。因而在这些区间上一致有 $|\widehat\mu(t)|\ll 10^{-c' a_j/j}$，其中 $c'>0$。从足够大的对数频率开始，被删去的区间位于 $[a_j-1,a_j+3b_j]$。在 $[0,V]$ 内它们的总长度是 $O(V/\log V)$，对每个区间再扩张任意固定宽度也一样。这里使用 $a_j=10^j$ 和 $\sum_{\ell\le j}a_\ell/\ell=O(a_j/j)$。

固定整数进制 $b\ge2$ 和 $h\in\mathbb Z\setminus\{0\}$。对 $0\le m<n$，$\log_{10}|h(b^n-b^m)|$ 与 $n\log_{10} b$ 相差一个仅依赖 $b,h$ 的有界量。删去 $n\log_{10}b$ 落在相应扩张区间中的 $n$，删去的整数个数在 $[0,T]$ 内为 $o(T)$（区间个数也只有 $O(\log T)$）。其余称为良好下标。对良好的 $n$ 及所有 $m<n$，上述 Fourier 界给出 $|\widehat\mu(h(b^n-b^m))|\ll_{b,h}(1+n)^{-2}$。展开平方就得到
$$
 \int\left|\sum_{\substack{n<T\\n\ \mathrm{良好}}}e^{2\pi i h b^nx}\right|^2\,d\mu(x)
 \ll_{b,h} T .
$$
在 $T=s^2$ 上，用切比雪夫不等式和 Borel–Cantelli 引理，归一化指数和几乎处处趋零。相邻平方数间隔 $o(T)$，被删下标总共 $o(T)$，故完整指数和也有此极限。对可数个 $b,h$ 同时应用 Weyl 判别法，得到 $\mu$-几乎处处绝对正规。

还可以避开一切代数数。取上述良好频带中长度趋无穷的连续整数区间 $I$，则 $|I|^{-1}\sum_{t\in I}|\widehat\mu(t)|^2\to0$。将此式写成关于 $(x,y)$ 的二重积分，若 $x\ne y\bmod1$，等比和的绝对值至多 $2/(|I|\,|1-e^{2\pi i(x-y)}|)$，在对角线上则等于 1。支配收敛表明极限为 $(\mu\times\mu)(\{x=y\})$。故 $\mu$ 无原子，超越数构成满测集。

## 对碰撞数的影响

对 $N=10^k$ 使用 $j=k-1$ 的零段。它在前 $N$ 位之内，给出 $L_{k-1}-k+1\gg N/k$ 个互相读到同一全零 $k$ 位词的起点。任意两个这样的尾数相距小于 $1/N$，故计入 $C_k$ 的有序对至少为这些起点数的平方。同词推出平方个碰撞的步骤已由 Lean 核验，本文的 Fourier 测度构造采用上面的书面证明。[同词碰撞 Lean 定理](Formal/DecimalBlocks/PellCollisionInverse.lean) · [维数为 1、允许指定任意慢衰减的另一构造](pell-collision-inverse.md)

这个结论还允许指定任意慢的速度。给定 $\phi(k)\to\infty$，改取 $u_j=\min(j,\phi(j+1))$、$L_j=\lfloor a_j/u_j\rfloor$。可取 $b_j=K(j+a_j/j+\sum_{\ell=J}^j L_\ell)$；它吸收了 $B$ 中多出的一份 $\max L_\ell$，并满足 $a_j/j\ll b_j=o(a_j)$。因 $a_j=10^j$，$\sum_{\ell\le j}b_\ell=o(a_j)$。于是坏对数频带在 $[0,V]$ 内的总长度仍是 $o(V)$，(1)、(2) 与正规性证明不变。得到的绝对正规且部分商有界的超越数满足 $C_k(x)\gg N^2/\min(k,\phi(k))^2$，对所有充分大的 $k$ 成立。

## 即使满词熵也不能反推定性节省

若仅要求每个整数进制的每个有限词都无限复现，则还能使 $C_k(x)\ge c_0 N^2$ 对每个充分大的 $k$ 成立，同时保持部分商全部有界。取固定 $0<\delta<\min(\sigma/10,1/100)$，置 $L_j=\lfloor\delta a_j\rfloor$、$b_j=3\delta a_j$。前面的卷积估计仍给出 (1)，因为 $\sum_{\ell\le j}L_\ell+\max_{\ell\le j} L_\ell\le(10/9+1)\delta a_j$。在 (2) 中，两个十进制指数除以 $a_j$ 分别至多 $1.3\delta-\sigma$、$1.3\delta-0.9$，均严格为负。这依然构造出一个正质量极限测度。零段给 $C_k(x)\gg\delta^2 N^2$。

对每个固定 $b,h$，在下标区间 $3a_j\le n\log_{10} b\le4a_j$ 中做指数平均。若 $m<n$ 同属该区间，则 $\log_{10}|h(b^n-b^m)|\in[3a_j-O_{b,h}(1),4a_j+O_{b,h}(1)]$。由 (1) 和后续步骤的 (2)，这些整数频率上的 $|\widehat\mu|\ll_{b,h}10^{-c_1a_j}$ 对某个 $c_1>0$ 一致成立。区间内有 $\asymp_b a_j$ 项，所以归一化指数和的平方积分为 $O_{b,h}(1/a_j)$，可对 $j$ 求和。Borel–Cantelli 和 Weyl 判别法给出轨道在这些下标区间上的等分布，即任意固定的 $b$ 进制词的频率在这些区间趋于相应区间长度。可数多个进制和频率同时成立。长好频带也仍保证无原子，故可以取到超越数。这说明即便所有词都出现、词熵达到 $\log 10$，指定的前 $10^k$ 个起点仍可在收缩短弧中发生正比例的成对集中。
