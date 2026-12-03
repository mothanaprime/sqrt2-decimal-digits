# 一个 18 次 Fourier 权函数给出的平方根数位下界

令 $A(N)$ 为非平方正整数 $m$ 的平方根在小数点后前 $N$ 个二进制位里 1 的个数。可得
$$
 \liminf_{N\to\infty}\frac{A(N)^2}{N}
 \ge C=\frac{4757987421828}{2180469296005}=2.1820932909009\ldots .
$$
若 $\sqrt2$ 的十进制从某处起全为 0、2，同一证书给前 $N$ 位中 2 的个数的平方除以 $N$ 的下极限至少为 $9C=19.6388396181\ldots$。两个结论均使用平方等式对所有比例窗口给出的质量下界。[整数尾、比例窗和三帽证书](binary-square-root-convolution.md)

## 一条适用于测度的不等式

设 $\nu$ 是正测度，质量为 $M$，且 $\nu*\nu=\lambda_{[0,1]}+E$，其中 $E$ 是质量 $\epsilon=M^2-1$ 的正测度。取非负实系数 $a_0,\ldots,a_d$，记
$$
 P(\theta)=\sum_{n=0}^d a_n\cos(n\theta),\qquad
 H(\theta)=\sum_{n\text{ odd}}a_n\sin(n\theta).
$$
若 $P\ge0$ 且 $|H|\le K$ 在整个实轴成立，则
$$
 \left(K+\sum_{n\text{ even}}a_n\right)\epsilon
 \ \ge\ \frac2\pi\sum_{n\text{ odd}}\frac{a_n}{n}-a_0. \tag{1}
$$
令 $z_n=\int e^{\pi i n x}d\nu(x)$。对偶数 $n>0$，有 $|z_n|^2=|\int e^{\pi i n s}dE(s)|\le\epsilon$，因为均匀部分在此频率积分为零。对 $P(\pi(x-y-1))\ge0$ 按乘积测度 $d\nu(x)d\nu(y)$ 求积，移项即得
$$
 \sum_{n\text{ odd}} a_n |z_n|^2
 \le a_0M^2+\sum_{n>0\text{ even}}a_n|z_n|^2
 \le a_0+\epsilon\sum_{n\text{ even}}a_n .
$$
另一面，$|z_n|^2\ge\operatorname{Im}(z_n^2)$。把各奇频相加，得到左端至少为
$\int H(\pi s)d(\lambda_{[0,1]}+E)(s)\ge(2/\pi)\sum_{n\text{ odd}}a_n/n-K\epsilon$。合并即得 (1)。有限加法基中的 Fourier 方法可参见 Yu 的工作；这里的输入是区间上连续的卷积测度下界。[Yu 2015](https://doi.org/10.1016/j.jnt.2015.04.007)

## 整数系数与复算

取 $d=18$、$K=251135$。从 $a_0$ 到 $a_{18}$ 依次为

```text
100010 192152 170338 139052 104170 71400 44957 26825 16729 12726
12133 12467 12082 10405 7739 4835 2418 876 175
```

记 $T_n$ 为第一类 Chebyshev 多项式。所需两条多项式下界是
$$
 \sum_{n=0}^{18} a_n T_n(x)\ge0,\qquad
 K-\sum_{n\text{ odd}}(-1)^{(n-1)/2}a_n T_n(x)\ge0
 \quad(-1\le x\le1).
$$
第一条取 $x=\cos\theta$。第二条取 $x=\sin\theta$ 给 $H(\theta)\le K$，奇性再给下界。用 $x=2u-1$ 变换到 $[0,1]$ 后，任一段上若每个 Bernstein 系数非负，则该段上的函数非负，因为基函数 $\binom{18}{j}u^j(1-u)^{18-j}$ 均非负。对其余段在中点二分，重复此检验。余弦权需 15 个叶区间，最大二分深度 7。正弦界需 7 个叶区间，深度至多 5。

Python 校验器经 $T_{n+1}=2xT_n-T_{n-1}$ 得到幂基，再换到 Bernstein 基。Lean 使用独立公式初始化：在 $n$ 次 Bernstein 基上 $T_n(2u-1)$ 的第 $j$ 个系数是 $(-1)^{n-j}\binom{2n}{2j}/\binom nj$。此式可由 $T_n(\cos\theta)=\operatorname{Re}(\cos(\theta/2)+i\sin(\theta/2))^{2n}$ 及 $u=\cos^2(\theta/2)$ 展开得到。升到 18 次后在第 $k$ 处再乘以 $\binom nj\binom{18-n}{k-j}/\binom{18}k$ 并求和。两份程序都用有理数完成中点细分。执行 `python3 binary_fourier_weight.py` 可复算区间计数以及最终常数。[Python 校验器](binary_fourier_weight.py) · [Lean 证书](Formal/DecimalBlocks/BinaryConvolutionMass.lean)

取 $\pi<355/113$，(1) 右端的第一项大于 $1001212740168/6041035$，左端系数恰为 $721886$，故 $2M^2\ge C$。二进制应用的归一化是 $A(N)/\sqrt{2N}$，十进制两数字假设下为 $A(N)/\sqrt{18N}$。Lean 核验了 Bernstein 系数、分割、$\pi$ 的有理上界及最后的常数消元。从平方递推到测度极限、式 (1) 的 Fourier 论证和 Bernstein 基非负性的应用在上文给出。

