# 十重位置和的平方和下界

固定[已列出的 21 个数字对](weak-sumset-alphabets.md)之一，并选其中任一数字 $\sigma$。$A$ 是实际 $\sqrt2$ 小数中写 $\sigma$ 的位置集，$U(N)$ 是前 $N$ 位落在该数字对之外的位数。记

$$u(m)=\#\{i,j\in A:i<j,\ i+j=m\},\qquad
T(N)=\sum_{m\le N:\ u(m)\ge10}u(m)^2.$$

则有

$$\liminf_{N\to\infty}\left(\frac{U(N)}{\sqrt N}+\frac{T(N)}{N}\right)>0.\tag{1}$$

特别地，取充分小的绝对常数 $c>0$。每当 $N$ 充分大且 $U(N)\le c\sqrt N$，两种数字各自都有 $T(N)\gg N$。若最大表示数为 $B$，十重中心至少有 $\gg N/B^2$ 个。即使不预设 $B$，也总有以下一项成立：至少 $c'N^{1/3}$ 个不同中心各有十种表示，或者某个中心有至少 $c'N^{1/3}$ 种表示。若这个颜色总共只有有限多个十重中心，则 $U(N)\gg\sqrt N$ 对所有大前缀都成立。所有隐常数可在这有限多个选择上统一。此处没有假定表示数有界。

这项结论现已推广到[全部 45 个数字对](weak-sumset-endpoints.md)。[共同中心定理](weak-common-sum-centres.md)另行计算两种数字在同一个整数上同时达到十重的情形。

## 在一个坏前缀中控制进位

反设沿 $N\to\infty$ 有 $U(N)=o(\sqrt N)$ 且 $T(N)=o(N)$。记 $A(t)=|A\cap[1,t]|$。每个 $t\le N$ 都有

$$\binom{A(\lfloor t/2\rfloor)}2\le\sum_{m\le t}u(m)\le 9t+T(N).$$

因此 $A(N/2)=O(\sqrt N)$。设 $z=\sum_{m\ge1}u(m)10^{-m}$，$d_m$ 是它通常展开的数位。取[参照小数证明](weak-sumset-alphabets.md)中该颜色的固定周期 $p$。对长 $2p+O(1)$ 的窗口重复其中的误差估计，以下两种坏起点在 $[1,N/2]$ 中都只有 $o(N)$ 个：

* $d_n\ne d_{n+p}$。
* $d_{n+1},\ldots,d_{n+p}$ 全为 0。

因为只要固定窗口的截断误差足够小，舍去清除 2、5 因子所需的固定前导位，就读到一个 $p$ 周期，且每周期至少有一个 9。终止参照从左取整时，读到的各位全为 9。对所有滑动起点求误差和，单个原始系数的总权重至多是一个固定几何级数；与不重叠分块一样，坏起点数至多 $O((A(N/2)+U(N)+1)(U(N)+1)+\log(2N))=o(N)$。端点可舍去固定步数及 $O(\log N)$ 个起点。

令 $c_n=\lfloor\sum_{h\ge1}u(n+h)10^{-h}\rfloor$，则 $u(n)+c_n=d_n+10c_{n-1}$。写 $b_n=(u(n)-9)_+$，有

$$ (c_n-1)_+\le\sum_{h\ge1} b_{n+h}10^{-h}.$$

对 $n\le N/2+2p$，右侧超出 $N$ 的部分为 $O_p(N10^{-N/2})$，因为 $u(j)\le j$。在剩下的和里应用带权 Cauchy–Schwarz，再按 $n$ 求和，得到 $\sum_{n\le N/2+2p}(c_n-1)_+^2\ll T(N)+o(1)=o(N)$。

还需排除通常的单位进位。除去 $o(N)$ 个起点后，接下来 $p$ 步上所有 $u\le9$、所有 $c\le1$，且至少一位 $d$ 非零。在这个窗口，若 $c_{j-1}=1$，则数位等式迫使 $u(j)=9$、$c_j=1$、$d_j=0$。故窗口内的非零位排除了 $c_n=1$。结合上段可知 $\sum_{n\le N/2}c_n^2=o(N)$。用数位等式与两个坏起点界即得

$$\sum_{p<n\le N/2}|u(n)-u(n-p)|^2=o(N).\tag{2}$$

## 用同一批位置制造十种表示

把 $A$ 截断在 $N/2$。写 $F(z)=\sum_{a\in A,\ a\le N/2}z^a$，$V(z)$ 的第 $n$ 项系数是该截集的严格无序表示数。于是 $F(z)^2=2V(z)+F(z^2)$。$V_n=u(n)$ 对 $n\le N/2$ 成立，其他系数在 $n\le N$ 有 $0\le V_n\le u(n)$，在 $n>N$ 为零。因此 $\sum_n V_n^2\le81N+T(N)$。

取随这列前缀充分慢趋向无穷的 $K$，令 $M=\lfloor N/K\rfloor$。可同时使 $K=o(\sqrt N)$、$T(N)=o(M)$、$U(N)=o(\sqrt M)$、上述坏起点数及式 (2) 的左侧均为 $o(M)$。取 $r=e^{-1/M}$，以下范数在 $z=re^{it}$ 上以 $dt/(2\pi)$ 计算。由 Parseval，$(1-z^p)V$ 的平方范数，前半段由 (2) 控制，剩余部分至多 $O_p(Ne^{-N/M})=o(M)$。且 $\|(1-z^p)F(z^2)\|_2^2\ll A(N/2)=O(\sqrt N)=o(M)$。由卷积恒等式及 Cauchy–Schwarz，

$$
\int |1-z^p|^2|F(z)|^2\,\frac{dt}{2\pi}
\le \|1-z^p\|_2\,\|(1-z^p)F(z)^2\|_2
=o(\sqrt M).
$$

左侧又等于 $\sum_n |\mathbf1_{A\cap[1,N/2]}(n)-\mathbf1_{A\cap[1,N/2]}(n-p)|^2r^{2n}$。因此 $[1,2M]$ 中沿步长 $p$ 改变成员身份的位置仅有 $o(\sqrt M)$ 个。

另一方面，$A(M)=O(\sqrt M)$ 来自开头的不等式（取 $t=2M$）。参照周期在前 $M$ 位给 $\gg M$ 个 9，因为 $U(M)=o(\sqrt M)$。求和进位等式得 $\sum_{n\le M}u(n)\ge\sum_{n\le M}d_n-c_M$，而 $c_M\le A(M)/9+10/81$。故 $\binom{A(M)}2\gg M$，从而 $A(M)\gg\sqrt M$。

除去距上述成员变化点至多 $9p$ 的位置和固定端点邻域，$A\cap[1,M]$ 仍有 $\gg\sqrt M$ 个位置 $a$，每个 $a+jp$（$|j|\le9$）都在 $A$ 中。取两个这样的好位置 $i<j$，且 $j-i>18p$。有 $\gg M$ 个无序选择，因为每个 $i$ 至多与 $18p$ 个太近的位置配对。对每一选择，同一个中心 $i+j$ 至少有十组严格不同的表示 $(i+hp,j-hp)$，$0\le h\le9$。所以

$$\sum_{n\le2M:\ u(n)\ge10}u(n)\gg M.$$

这与 $T(N)=o(M)$ 矛盾，证明 (1)。

[有界表示数情形的独立证明](weak-tenfold-fourier.md) · [Lean 的有限位置配对](Formal/DecimalBlocks/WeakTenfoldFourier.lean) · [Lean 的平方和计数转换](Formal/DecimalBlocks/WeakBinarySumset.lean)。Parseval 估计、稀疏进位求和与尺度选择由本页的书面证明给出。
