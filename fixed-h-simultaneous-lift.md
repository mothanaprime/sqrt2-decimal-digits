# 同一尺度上多个系数同时突破一倍位数

记 $Q=10^h$，$R_h(e)$ 为具有某个 $I\ge0$ 使 $\|(10^I+\ell)\sqrt2\|\le e$ 的不同 $1\le\ell<Q$、$10\nmid\ell$ 的数目。原变量为 $k=Q-\ell$。以下只讨论固定 $\sqrt2$。对无穷多个 $h$（可取 $n=3h$），有绝对常数 $c_1,c_2>0$ 使
$$R_h\big(10^{-h}\exp(-c_1\sqrt{\log h})\big)\ \ge\ c_2\sqrt{\log h}.$$
这在同一尺度上同时给出无界多个不同系数与趋于零的相对误差 $10^h e$。见证都可取 $h<I\le h+O(\log h)$。原题要求 $R_h(27\cdot10^{-4h})\ge (3h)^{0.011}$，仍未达到。

更具体地，存在趋于无穷的整数 $H$，使下述断言成立。取 $0<\eta\le1/10$，整数 $m\ge1$，设 $s=\lceil\log_{10}(C/\eta)\rceil$；若 $ms\le\tfrac12\log_{10}H$，则 $[H,2H)$ 中至少 $\gg \sqrt H$ 个 $h$ 满足 $R_h(2\eta/Q)\ge m$。这里 $C$ 是绝对常数。固定任意 $m$，可取 $\eta=H^{-1/(4m)}$，在无穷多个 $h$ 上得到 $m$ 个见证，误差 $O(10^{-h}h^{-1/(4m)})$。同时取 $m\asymp\sqrt{\log H}$、$\eta=\exp(-c\sqrt{\log H})$ 即得上面的结论。

## 单位保持最后一位，并把误差缩小

置 $\alpha=\sqrt2$，$U=(3+2\sqrt2)^6=19601+13860\sqrt2$。其共轭是 $U^{-1}$，在 $\mathbb Z[\sqrt2]/10$ 中 $U=1$。给定 $h,j$，写 $\lambda=Q/U^j$。取整数 $a,b$ 满足 $b\equiv1\pmod{10}$、$|a-b\alpha|\le\eta$，并取一个时间偏移 $r\ge1$。若
$$1\le\lambda\le2,\qquad \tfrac14\le b-\lambda10^r\le\tfrac12,$$
定义 $a'+B\alpha=U^j(a+b\alpha)$、$I=h+r$、$\ell=B-10^I$。则
$$\frac{\lambda\ell}{Q}=(b-\lambda10^r)+\frac{1-U^{-2j}}{2\alpha}(a-b\alpha),\qquad
 |a'-B\alpha|=U^{-j}|a-b\alpha|\le 2\eta/Q.$$
第一式右侧严格在 $0$ 与 $1$ 之间，故 $0<\ell<Q$。又 $\ell\equiv B\equiv b\equiv1\pmod{10}$。于是 $I,\ell$ 给出一个符合原系数范围的真实命中。[Lean 的单位余数、两个嵌入与区间检验](Formal/DecimalBlocks/FixedHSimultaneousLift.lean)

## 在一个实参数区间内安排多次命中

在任何长度 $C_0/\eta$ 的正数区间内，都有一个 $b\equiv1\pmod{10}$ 满足 $\|b\alpha\|\le\eta$。理由是二次范数给 $\|q(10\alpha)\|\ge1/(40q)$，故 $10\alpha$ 的相邻收敛分母之比有绝对上界。取不超过区间内备选项个数的最大收敛分母 $v$。连续 $v$ 次旋转是圆上的 $O(1/v)$ 网，因为将角度替换为该收敛分数时，各点移动不到 $1/v$。对数列 $(10t+1)\alpha$ 的任意一段均适用。增大 $C_0$ 即得断言。

从参数区间 $J_0=[5/4,3/2]$ 开始。设前一步区间的长度为 $10^{-(i-1)s}/4$，置 $r=is$。所有使
$$J_i=[(b-1/2)10^{-r},(b-1/4)10^{-r}]\subset J_{i-1}$$
成立的实数 $b$ 构成长 $10^s/4-1/4$ 的区间。令 $C$ 足够大，每次都能从该区间选择上述 $b_i$ 及最近整数 $a_i$。于是对任何 $\lambda\in J_m$，同一个单位缩放可以同时使用全部 $m$ 行；终区间的长度为 $10^{-ms}/4$。取 $D=10^s$、$G=C_0/\eta$，这一步只需 $G\le(D-1)/4$，已对所有 $m$ 作 [Lean 归纳验证](Formal/DecimalBlocks/FixedHSimultaneousLift.lean)。

## 用真正的十进尺度实现这个参数

取 $\theta=\log_U10$。它是无理数，因为 $10^v=U^w$（$v,w>0$）两边的二次域范数分别为 $10^{2v}$ 与 1。令 $H$ 遍历 $\theta$ 的收敛分母。相位 $\{h\theta\}$，$H\le h<2H$，至多移动 $1/H$ 就能与一张平移过的 $H$ 等分网一一对应（以 $h-H$ 乘收敛分数，初相位保留）。$\log_U J_m$ 是 $[0,1]$ 内长 $\gg10^{-ms}$ 的区间，故其中至少有 $\gg H10^{-ms}\gg\sqrt H$ 个实际相位。取 $j=\lfloor h\theta\rfloor$，便得到 $Q/U^j\in J_m$。

若两行产出同一个 $\ell$，则
$$\|(10^{h+is}-10^{h+i's})\alpha\|\le4\eta\,10^{-h}.$$
两个不同下标不超过 $h+O(\log h)$，这与固定代数无理数对非零两项十幂差的[稀疏频率分离](pell-modular-counts.md)矛盾，统一适用于充分大的 $h$。因此全部 $m$ 个系数确实不同。这里的深层输入只用于最后去重。[Schlickewei 的子空间定理](https://www.numdam.org/item/CM_1992__82_3_245_0/)

同一个 $U^j$ 保持每行的整数范数。因 $b_i=O(10^{is})$，这些见证满足
$$0<|(a_i')^2-2B_i^2|=|a_i-b_i\alpha|\,|a_i+b_i\alpha|\ll\eta10^{ms}\ll\sqrt h.$$
在原题精度，任何无限见证序列都满足 $I/h\to\infty$ 且 $\log_{10}|(a')^2-2B^2|=I+o(I)$。[高精度见证的范数](fixed-h-coefficient-patterns.md) 这说明若想把本构造推进至原精度，还须产生数量级截然不同的初始范数。

也可以使平方根命题完全避开子空间定理。将 $[1/4,1/2]$ 分成 $m$ 个分隔的小区间 $V_i$，各长 $1/(16m)$、间距至少 $1/(16m)$。在第 $i$ 步选 $b_i$ 时，在上一步区间两端各留常数乘 $10^{-r}$ 的余量。选好 $a_i$ 后改取使 $b_i-\lambda10^r+(a_i-b_i\alpha)/(2\alpha)\in V_i$ 的闭区间；移动量不足 $10^{-r}/10$，仍嵌在上一步中。现在只需取 $s=\lceil\log_{10}(Cm/\eta)\rceil$，使每段候选 $b$ 的长度仍大于 $C_0/\eta$。实现缩放后，上式与真实 $\lambda\ell_i/Q$ 至多相差 $U^{-2j}\eta/(2\alpha)=O(Q^{-2})$，远小于小区间之间距离，所以不同 $i$ 必给不同 $\ell_i$。这个版本同样给出开头的 $\sqrt{\log h}$ 同时改进和固定 $m$ 的推论；带 $s=\lceil\log_{10}(C/\eta)\rceil$ 的一般式使用上一段分离。
