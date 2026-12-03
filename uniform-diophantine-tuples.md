# 整数矩给出各维数下一致丢番图元组的显式构造

Pell 窗口中的未知起始相位，可以用不依赖这个相位的整数系数消去。同一方法对向量起始相位也有效。以下采用 Adiceam、Solomon 与 Weiss 的定义 5.1。设 $s>d\ge1$。一组 $\theta_1,\ldots,\theta_s\in\mathbb R^d$ 具有类型 $\Phi$，指对每个 $T\ge1$、每个 $\xi\in\mathbb R^d$，都有同一个下标 $i$ 使
$$
 \|u\cdot(\xi-\theta_i)\|\ge\Phi(T)
 \quad\text{对一切 }u\in\mathbb Z^d,\quad 0<|u|_\infty\le T .
$$
这里左端是到最近整数的距离。该文 §8 提出了寻找这种元组的显式例子的问题，§5 的度量定理以几乎处处的量词给出一组可达到的改进指数。[ASW，定义 5.1、定理 5.2–5.3、§8](https://arxiv.org/pdf/1907.03501)

**显式结论。** 设 $\alpha\in\mathbb R^d$ 满足对每个非零 $v\in\mathbb Z^d$ 有 $\|v\cdot\alpha\|\ge c_0|v|_\infty^{-d}$，并令 $t_i$ 为任意 $s$ 个互异整数。取 $\theta_i=t_i\alpha$。那么存在仅依赖 $d,s,t_i,c_0$ 的 $c>0$，使这个元组具有类型
$$
           \Phi(T)=c T^{-d(s+1)/(s-d)} .                              \tag{1}
$$
可以具体取 $t_i=i-1$ 和 $\alpha=(\lambda,\lambda^2,\ldots,\lambda^d)$，其中 $\lambda=2^{1/(d+1)}$。所有点都在一条直线上。

**证明。** 对每个 $i$ 任取见证 $u_i\ne0$，$|u_i|_\infty\le T$，选整数 $p_i$ 使 $e_i=p_i-u_i\cdot(\xi-t_i\alpha)$ 满足 $|e_i|=\|u_i\cdot(\xi-t_i\alpha)\|$，记 $E=\max_i|e_i|$。取
$$
 U=\left\lceil(4sT)^{d/(s-d)}\right\rceil .
$$
把 $[0,U]^s$ 中的整数向量 $v$ 映到 $\sum_i v_i u_i\in\mathbb Z^d$。定义域有 $(U+1)^s$ 个元素，像只有至多 $(2sTU+1)^d$ 个；由 $U^{s-d}\ge(4sT)^d$ 即知严格不等。因此存在非零 $n\in\mathbb Z^s$ 使 $|n|_\infty\le U$ 且 $\sum_i n_i u_i=0$。

置 $M_j=\sum_i n_i t_i^j u_i\in\mathbb Z^d$。有 $M_0=0$，并且至少一个 $M_j$（$1\le j<s$）非零，否则对每个坐标应用同一可逆的范德蒙德矩阵，将推出每个 $n_i u_i=0$，进而 $n=0$。取第一个非零矩 $M_j$，以 $n_i t_i^{j-1}$ 加权误差。由于 $M_{j-1}=0$，得到
$$
  \sum_i n_i t_i^{j-1} e_i
       = \sum_i n_i t_i^{j-1} p_i + \alpha\cdot M_j .
$$
其绝对值至少为 $c_0 |M_j|_\infty^{-d}$。若 $D=\max(1,\max_i|t_i|)$，则左侧绝对值至多为 $sUD^{s-2}E$，且 $|M_j|_\infty\le sUTD^{s-1}$，故
$$
  E\ge c_{s,d,D,c_0}T^{-d} U^{-(d+1)}\gg_{s,d,D,c_0} T^{-d(s+1)/(s-d)} .
$$
对每个 $i$，可取 $u_i$ 为有限非空集合 $0<|u|_\infty\le T$ 中使该距离最小的向量。如此选择后，上式即证明 (1)。

具体代数例中，$X^{d+1}-2$ 由 Eisenstein 判别法不可约。取最近整数 $a$，$z=v_1\lambda+\cdots+v_d\lambda^d-a$ 是非零代数整数。其他 $d$ 个共轭的绝对值均为 $O_d(|v|_\infty)$，因为 $|a|=O_d(|v|_\infty)$。整数范数的绝对值至少为 1，给出所需的对偶坏逼近界。全部常数可从这些有限估计取出。

**与几何的联系。** 把 (1) 代入 ASW 定理 5.2，其显式格并集在 $\mathbb R^{d+1}$ 的可见距离为
$$
 V(\delta)\ll_{d,s}\delta^{-d-d^2(d+1)/(s-d)}
$$
（这里用上面的具体节点）。即每条长至该尺度的线段到这个集合的距离至多为 $\delta$。对任意固定 $\eta>0$ 可选有限 $s$，使上界为 $O_{d,\eta}(\delta^{-d-\eta})$。在 $d=1$，从本文的下界及 Pell 分母构造还可读出具体二次元组的临界指数：对互异的非零整数 $t_i$，将自由 $x$ 的定理用于 $t_i^{-1}$ 的有理节点并统一清常数分母，或直接将移位写成 $\sqrt2/t_i$，即得指数 $(s+1)/(s-1)$；更强幂次与所构造的同时有理逼近相矛盾。比较移位 $\sqrt2/t_i$ 时，若 $\|n(t_i x-\sqrt2)\|\le E$，取 $u=t_i n$ 便得到 $\|u(x-\sqrt2/t_i)\|\le E$，分母上限只乘固定常数。[ASW 定理 5.2](https://arxiv.org/pdf/1907.03501) · [固定节点的下界与匹配构造](prime-stride-sharpness.md)

ASW 已在一维两个节点的情形给出坏逼近差值的类型 $T^{-3}$。他们的定理 5.3 以 Lebesgue 几乎处处为条件，纯幂代入其收敛判据要求指数严格大于 $d(s+1)/(s-d)$。上述证明直接指定代数参数并取得这个端点。该比较涉及原文明确的两条定理；其他论文的优先权仍需核对。各维数下该具体元组是否能有更强幂次（$d>1$），以及所有元组中最好的可能指数，本文均未判定。[ASW 原文](https://arxiv.org/pdf/1907.03501) · [有限格并集的后续研究](https://arxiv.org/abs/2303.14719)

## 非退化曲线上的端点例子与可见距离

有理节点也可使用。若 $t_i=b_i/D$，则把向量换成 $\alpha/D$，它仍然对偶坏逼近，因为 $\|z/D\|\ge\|z\|/D$。固定单项式曲线
$$ F_{ij}(x)=x^{(i-1)(d+1)+j},\qquad
      1\le i\le s,\quad 1\le j\le d,\quad x>0 . $$
这些指数都是不同的正整数。各坐标一阶至 $sd$ 阶导数的 Wronskian 等于一个非零常数乘 $x$ 的某次幂，常数中含这些指数的范德蒙德积，故该曲线处处非退化。取任意正有理数 $a=A/B$（既约）使 $v_2(a)=1$。$Bx^{d+1}-A$ 满足 Eisenstein 判别法，故正根 $x=a^{1/(d+1)}$ 次数为 $d+1$。这次 $x$ 可非代数整数，但固定 $B$ 时 $Bx$ 为代数整数；用 $B^d$ 清掉 $x,\dots,x^d$ 的分母即可照用域范数下界。此时各行 $F_i(x)$ 恰为互异有理倍数 $a^{i-1}(x,\dots,x^d)$，因而满足相同指数 (1)。上述正有理 $a$ 稠密（可取任意大奇分母及模 4 为 2 的分子，约去公因子不改变 2 赋值）。这给出了这条具体非退化曲线上稠密的一组端点例子。常数随点而变。

上述几何可见距离还可用标准格对偶改进为 $V(\delta)\ll\delta^{-\tau}$，其中 $\tau=d(s+1)/(s-d)$。具体地，在主方向上写线段为斜率 $\xi$ 的图，取 $T=(d+1)/\delta$，以及由 (1) 给出的 $i$。置 $w=\xi-\theta_i$，格 $\{((k+nw)/\delta,n/L):k\in\mathbb Z^d,n\in\mathbb Z\}$ 的对偶向量是 $(\delta u,L(v-u\cdot w))$。取 $L=(d+1)\max(1,1/\Phi(T))$ 后，非零对偶向量的欧氏范数至少为 $d+1$。Banaszczyk 的欧氏转移界使原格覆盖半径至多 $1/2$。在含有线段中点时间及截距的目标处应用它，产生一个在时间窗内且空间误差至多 $\delta$ 的格点。坐标轮换处理所有主方向。[Banaszczyk，转移定理](https://doi.org/10.1007/BF01445125) · [研究稿中的格及对偶计算](manuscript/uniform-tuples.tex)

上面的有限矩估计和对每个移动点选出一个移位的完整量词均已形式化，形式化以给定的对偶丢番图下界为前提；数域范数例子、曲线和几何转移为书面证明。[Lean 定理 uniform_tuple_type](Formal/DecimalBlocks/UniformDiophantineTuple.lean)

对任意 $d+1$ 个移位还有独立的逐尺度上界 $O_d(T^{-2d})$。它约束所有元组的可能指数，$d>1$ 时与上面的构造之间仍有差距。[通用上界的有限格构造](uniform-tuple-obstructions.md)
