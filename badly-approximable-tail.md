# 有界连分数能否排除只有 0 和孤立 2 的小数？

令 $K$ 为 $[0,1)$ 中十进制只用 0 和 2、且没有连续 22 的数，包含 0。二次无理数的正则连分数最终周期，所以部分商有界，因而存在常数 $c>0$，使每个整数 $p$ 和正整数 $q$ 都满足
$$
|x-p/q|\ge c/q^2.
$$
满足这个条件的实数称为坏逼近数。$K$ 里有很多坏逼近数，因而仅由这个有理逼近不等式推不出 $\sqrt2$ 的尾部必定离开 $K$。若沿连分数路线继续，最终周期性或特定的 Pell 方程还包含未被这个不等式利用的信息。

## 一个明写的例子

令 $r_n=5\cdot2^n-1$，并取
$$
u=10^{-2}+\sum_{n\ge0}10^{-r_n},\qquad x=2u.
$$
$x$ 的 2 在第 $2,4,9,19,39,\ldots$ 位，故 $x\in K$。对所有 $p\in\mathbb Z,q\ge1$，这个具体的数满足 $|x-p/q|\ge1/(206q^2)$。

为证此式，从 $u_0=101/10000=[0;99,101]$ 出发。将 $u$ 截到 $r_n$ 得到 $p/q$，其中 $q=10^{r_n}$。由于 $r_{n+1}=2r_n+1$，下一截断为
$$
\frac pq+\frac{1}{10q^2}.
$$
若 $p/q=[0;a_1,\ldots,a_l]$，$l$ 为偶数且 $a_l\ge2$，则下一个正则连分数是在原末尾追加
$$
9,\ 1,\ a_l-1,\ a_{l-1},\ldots,a_1.
$$
这就是连分数折叠公式在这里的取值。直接证明可取 $E(a)=\left(\begin{smallmatrix}a&1\\1&0\end{smallmatrix}\right)$，令 $M=E(a_1)\cdots E(a_l)=\left(\begin{smallmatrix}q&q'\\p&p'\end{smallmatrix}\right)$。由于 $l$ 为偶数，$qp'-pq'=1$。恒等式
$$
E(9)E(1)E(a_l-1)=
\begin{pmatrix}10&-1\\1&0\end{pmatrix}E(a_l)
$$
说明新矩阵是 $M\left(\begin{smallmatrix}10&-1\\1&0\end{smallmatrix}\right)M^{\mathsf T}$，其第一列为 $(10q^2,10pq+1)^{\mathsf T}$。新长度为 $2l+2$，末位为 $a_1=99$。由归纳，每次所得的所有部分商都在 1 到 101 之间，且保留上一次的整个连分数作为前缀。因此极限 $u$ 的部分商也都在这个范围。[折叠公式的原始研究](https://www.numdam.org/item/JTNB_2002__14_2_603_0/) · [Shallit 对倍增指数级数的研究](https://cs.uwaterloo.ca/~shallit/Papers/scf.pdf) · [Lean 中的矩阵恒等式及所有有限截断](Formal/DecimalBlocks/BadTailFolding.lean)

对部分商至多为 $A$ 的实数，各连分数收敛分数 $P/Q$ 的误差严格大于 $1/((A+2)Q^2)$，这是将下一完整商及前一个分母代入收敛分数误差公式所得。其余既约分数由 Legendre 判据有误差至少 $1/(2Q^2)$。所以 $|u-P/Q|\ge1/(103Q^2)$，未约分只会使右侧更小。将 $P/Q=p/(2q)$ 代入再乘 2，即得 $x$ 的不等式。这里的例子在前 $N$ 位只有 $O(\log N)$ 个 2，[平方等式的计数下界](sparse34-count.md)已经排除了它作为 $\sqrt2$ 的尾部。

## 同时要求 2 出现得频繁

$K$ 满足
$$
K=\tfrac1{10}K\ \cup\ (\tfrac15+\tfrac1{100}K).
$$
两种分支分别在前面加上 0 和 20。取开区间 $(0,1)$，两个像 $(0,1/10)$ 和 $(1/5,21/100)$ 互不相交且都包含在原区间中。两个相似映射没有共同不动点，满足一维不可约性。由 Kleinbock–Weiss 的推论 1.2 及其对自相似集的应用（作者稿第 23–24 页），并用 Hutchinson 的维数公式，
$$
\dim_H(K\cap\mathrm{Bad})=\dim_H K=\frac{\log((1+\sqrt5)/2)}{\log 10}.
$$
右侧是 $10^{-s}+10^{-2s}=1$ 的正根。由于代数数只有可数多个，删去所有代数数也不改变此维数。[Kleinbock–Weiss 作者全文，第 24 页](https://people.brandeis.edu/~kleinboc/Pub/bad.pdf#page=24) · [Hutchinson，§5.3](https://maths-people.anu.edu.au/~john/Assets/Research%20Papers/fractals_self-similarity.pdf)

更具体地，令 $K_6$ 只由六位串 $200000$、$202000$ 自由拼接而成。它仍在 $K$ 中，两种首块相似映射的压缩比均为 $10^{-6}$，在 $(0,1)$ 的像互不相交。相同定理给出
$$
\dim_H(K_6\cap\mathrm{Bad})=\frac{\log 2}{6\log 10}>0 .
$$
每个这样的 $x$ 在每个 $1\bmod6$ 的正位置都有 2。令 $A$ 为其 2 的位置集合，则 $|A\cap[1,N]|\ge N/6-1$，且 $A+A$ 包含所有 $2\bmod6$ 的正整数。因此，坏逼近性、平方根量级的数位计数下界和和集正下密度可以同时在这种尾部中出现。[和集必要条件](sumset34.md)

还可以同时要求小数具有**正的词熵**，即不同 $k$ 位串数 $p(k)$ 满足 $\lim_{k\to\infty}k^{-1}\log p(k)>0$。极限由 $p(k+l)\le p(k)p(l)$ 存在。十进制词熵为零的所有实数构成零维集，证明如下。固定 $\varepsilon>0$，这样的序列能选到一个 $k$ 使 $p(k)\le e^{\varepsilon k}$。对给定的 $k$ 和这组许可的 $k$ 位串，前 $jk$ 位最多有 $e^{\varepsilon kj}$ 种，故对应的 Hausdorff 维数至多 $\varepsilon/\log10$。对 $k$ 和许可串集取可数并，再让 $\varepsilon$ 趋零。故从 $K_6\cap\mathrm{Bad}$ 删去词熵为零的点后，余集仍有相同正维数，其成员也满足代数无理数所须的超线性子词复杂度。若继续沿二次方程这条路线，一个目标是找出直接依赖 $X^2-2$ 的必要条件，再用上述集合检验它的区分能力。
