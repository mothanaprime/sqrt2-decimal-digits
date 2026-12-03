# 从 Ridout 定理得到更近的共同观察位置

设 $x>0$ 为代数无理数。给定起始位置 $N$ 与词长 $r$，能找到同一个位置 $n\ge N$，使以下条件对每个整数 $a\ge1$ 和每一族 $r$ 位词 $W$ 同时成立。在 $a\le m<a+10^r$ 的整数中，$mx$ 从位置 $n$ 起的 $r$ 位词属于 $W$ 的乘数至多有 $11|W|$ 个。对任意 $\varepsilon>0$，可以取
$$
 n\le N+r+\varepsilon(N+r)+O_{x,\varepsilon}(1).
$$
这里第一个小数位的位置编号为 0。对于固定 $r$，等待长度 $n-N=o(N)$。对 $\sqrt2$，此前由二次范数给出显式期限 $n\le2N+r$。Ridout 期限在 $r=o(N)$ 时具有更好的渐近阶，所用常数未给出有效值。例外乘数必须在每个足够晚的位置都避开 7。以上结论提前了其中一个可用于计数的观察位置，窗口里的例外计数上界仍为 $11\cdot9^r$。[二次范数的显式期限](Formal/DecimalBlocks/QuadraticWindows.lean) · [Ridout 窗口形式化](Formal/DecimalBlocks/RidoutWindows.lean)

## 为什么带上 $2,5$ 的绝对值有帮助？

用 $S=\{2,5\}$，并记 $Q_S$ 为 $Q$ 最大的 $S$-光滑因数。Ridout 定理给出，对每个 $\delta>0$，都存在 $c_{x,\delta}>0$，使所有既约 $P/Q$（$Q\ge1$）满足
$$
 |x-P/Q|\ \ge\ c_{x,\delta}\,Q_S Q^{-2-\delta}.
 \tag{1}
$$
带权逼近定理中只取分母端的有限素数集，有限多个例外可吸收到常数。具体到 $P=0$ 时只有 $Q=1$，因 $x>0$ 同样可并入常数。[Ridout 原论文](https://doi.org/10.1112/S0025579300001182) · [Adamczewski–Bell，第 4.1.3 节](https://adamczewski.perso.math.cnrs.fr/Chapter25.pdf)

现在任取 $v\ge1,P_0\in\mathbb Z$，把 $P_0/(10^Nv)$ 约分，得分母 $Q$。因为 $Q\mid 10^Nv$，有 $Q/Q_S\le v$ 和 $Q\le 10^Nv$。代入 (1) 得到
$$
 \left|x-\frac{P_0}{10^Nv}\right|
 \ge c_{x,\delta}Q^{-1-\delta}/v
 \ge c_{x,\delta}\,10^{-(1+\delta)N}v^{-2-\delta}.
 \tag{2}
$$
对 $s=u/v$，取 $P_0=v\lfloor10^Nx\rfloor+u$、$y_N=\{10^Nx\}$。将 (2) 乘以 $10^N$ 就得到尾数的统一分离
$$
 |y_N-u/v| \ge c_{x,\delta}\,10^{-\delta N}v^{-2-\delta}.
 \tag{3}
$$

## 从尾数分离到一个短的期限

取正整数 $t$ 并令 $\delta=1/t$。选择自然数 $C$ 使 $10^C c_{x,1/t}^{\,t}\ge1$。对所有分母 $v\le D=10^r$ 的有理数 $s$，(3) 给出
$$
 1\le 10^{C+N+(2t+1)r}|y_N-s|^t.
$$
令 $T=r+\lfloor(C+N+r)/t\rfloor$。整数除法保证 $t(r+1+T)>C+N+(2t+1)r$，所以 $10D\cdot10^T |y_N-s|>1$。这正是项目中十倍映射分母引理的假设，保证在 $[N,N+T]$ 有一个尾数落在合适的有理逼近窗口。应用单个数位区间的装箱不等式即得共同观察性质。对任意 $\varepsilon$ 先固定 $t$ 使 $1/t\le\varepsilon$，便有开头的期限。[区间分母引理](Formal/DecimalBlocks/LinearOrbit.lean) · [乘数装箱](Formal/DecimalBlocks/MultiplierPacking.lean)

Lean 命题 <code>RidoutDenominators x t C</code> 是 (2) 的整数幂形式。<code>ridout_tail_separation</code> 验证了 (2) 到 (3)，<code>ridout_word_window</code> 验证了从 (2) 到共同计数窗口及其整数期限。代数性蕴含 (2) 的部分在上文引用 Ridout 定理完成。[Lean 源码](Formal/DecimalBlocks/RidoutWindows.lean)
