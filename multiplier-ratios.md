# 哪些固定倍率能压低同时例外的数量？

设 $x>0$ 无理，$E_x$ 是使 $mx$ 的十进制小数中只有有限个 7 的正整数 $m$。对每个正整数 $c$，记
\[
P_{x,c}(a,r)=\#\{a\le m<a+10^r:m\in E_x,\ cm\in E_x\}.
\]
若 $c$ 不是 10 的幂，则存在仅依赖于 $c$ 的常数 $B_c$ 和 $\rho_c<9$，使
\[
P_{x,c}(a,r)\le B_c\rho_c^r=o(9^r).
\]
该估计对 $a$ 和无理数 $x>0$ 一致。因而对于 $x=\sqrt2$，假如某列窗口中的例外数占 $9^r$ 的固定正比例，其中几乎每个例外 $m$ 都使任何预先固定的有限组非 10 幂倍数 $c_1m,\dots,c_sm$ 各有无穷多个 7。这由对每个 $c_i$ 的界取并得到。[倍数 2 的精确增长率](doubled-exceptions.md)

## 整数见证

对每个非 10 幂 $c$，存在整数 $t$，它的十进制表示没有 7，而 $ct$ 含有一个 7。剥去 $c$ 的末尾零写成 $c=10^aC$，只需考虑 $C$。若 $C\equiv1\pmod {10}$，由 $C>1$ 可写 $C=1+10^j u$，其中 $j\ge1$，$10\nmid u$。取唯一的数字 $b\equiv7-u\pmod {10}$，它不等于 7。令 $t=1+b10^j$，则
\[
Ct=1+(u+b)10^j+ub10^{2j}.
\]
右数第 $j+1$ 位恰为 7。

若 $C$ 的个位在 2 至 9，只需知道 $C\bmod100$。每个余数都有一个没有 7 的两位以内整数 $t$，使 $Ct$ 的最后两位之一等于 7。下表列出了覆盖每种个位的候选集合。例如 $C\equiv3\pmod {10}$ 时，总能取 $t=9$。对表内其他行只需遍历 $C$ 的十位 0 至 9。[Lean 核验的有限断言及完整整数引理](Formal/DecimalBlocks/RatioWitness.lean)

| $C$ 的个位 | 可选的 $t$ |
|---|---|
| 2 | 35, 1, 3, 6, 11, 18 |
| 3 | 9 |
| 4 | 5, 3, 4, 8, 9, 18 |
| 5 | 5, 15 |
| 6 | 45, 1, 2, 6, 11, 12 |
| 7 | 1 |
| 8 | 15, 2, 4, 9, 12, 24 |
| 9 | 3 |

## 把整数见证变成真实小数的禁词

取 $L\ge1$ 使 $c,t,ct<10^L$。把 $t$ 补前导零写成 $L$ 位，后接 $L$ 个零，得长度 $K=2L$ 的无 7 词 $w$。任取实数 $y\ge0$，若 $w$ 从 $y$ 的某个小数位开始，设该处的十进制尾数为 $z$。根据后半段的零，$10^Lz=t+e$，其中 $0\le e<10^{-L}$。于是
\[
ct\le 10^Lcz=ct+ce<ct+1\le10^L .
\]
所以 $cz<1$，该处 $cy$ 的前 $L$ 位就是 $ct$ 补零后的表示，因此含有 7。举例来说，$c=3$ 时甚至可直接用两位词 90：原数出现 90 的任何位置，三倍后相应首位必是 7。例如 $.90\ldots$ 乘 3 落入 $[2.70,2.73)$，取小数部分即可读出。[实数进位的 Lean 证明](Formal/DecimalBlocks/RatioCylinder.lean)

若 $y=mx$ 及 $cy$ 都最终避 7，$y$ 的尾部除了不能含 7，还不能含 $w$。分割长为 $r$ 的尾部词，每个完整的 $K$ 位小块至多有 $9^K-1$ 种，剩余 $r\bmod K$ 位至多有 $9^{r\bmod K}$ 种。原有的乘数滑窗定理把许可词数乘以 11，得到
\[
P_{x,c}(a,r)\le11\,9^{r\bmod K}(9^K-1)^{\lfloor r/K\rfloor}.
\]
取 $\rho_c=(9^K-1)^{1/K}$ 即得严格小于 9 的指数。该构造优先保证对每个固定 $c$ 都成立，专门分析某个 $c$ 的进位可以给出更好的常数与指数。[九字母禁词计数](Formal/DecimalBlocks/ExtraForbiddenWord.lean) · [统一指数界与极限](Formal/DecimalBlocks/MultiplierRatios.lean)

## 10 的幂

若 $c=10^a$，则 $cmx$ 只是把 $mx$ 的小数点移动了 $a$ 位，同时例外等同于 $m$ 本身例外。在阶乘稀疏数 $x_*=\sum_{j\ge3}10^{-j!}$ 上，$[1,10^r)$ 中有恰好 $9^r-1$ 个例外乘数，因此 10 的幂是所有无理数一致估计的真实例外。对 $x=\sqrt2$ 是否能控制整个 $E_x$ 仍待证明。[稀疏反例](sparse-copies.md)

## 整个例外集的一种充分条件

记 $\Omega_x$ 为十进制尾数的极限集。只要某个非 10 幂正整数 $c$ 和某个无理数 $y\in[0,1)$ 满足 $y,\{cy\}\in\Omega_x$，整个 $E_x$ 就满足同一 $o(9^r)$ 界。原因是十进制读数在无理点附近局部恒定，故每个 $m\in E_x$ 都使 $my$ 和 $mcy$ 从第一位起避 7；把 $m$ 计入 $P_{y,c}$ 即可。对预定的 $c$，界仍对起点及所有满足条件的 $x,y$ 一致。此条件中允许自行选择 $c$，增大了在 $\sqrt2$ 的尾数极限集中寻找无理见证的范围。当前仍缺一对可证的见证。[聚点读数的继承](Formal/DecimalBlocks/DoubledExceptions.lean) · [任意非 10 幂倍率的条件性定理](Formal/DecimalBlocks/MultiplierRatios.lean)

这个充分条件还有一个拓扑限制。若 $\Omega_x$ 是乘 10 映射的一个无限极小闭集，则其中不存在上述一对点。事实上，极小性使 $y$ 的乘 10 轨道在 $\Omega_x$ 稠密；若 $cy$ 也在其中，由乘 $c$ 与乘 10 交换及连续性，便有 $c\Omega_x\subseteq\Omega_x$。因 $10$ 与 $c$ 乘法独立，Furstenberg 的定理 IV.1 断言两者生成的半群作用在无理点 $y$ 上的轨道在整个圆周稠密。这会迫使 $\Omega_x$ 等于全圆，而圆周中 $0$ 自成一个闭不变集，与极小性矛盾。这个推论说明，仅找到一个无理聚点还不足以应用倍率判据。[Furstenberg, *Disjointness in Ergodic Theory, Minimal Sets, and a Problem in Diophantine Approximation*, 定理 IV.1](https://mathweb.ucsd.edu/~asalehig/F_Disjointness.pdf#page=48)
