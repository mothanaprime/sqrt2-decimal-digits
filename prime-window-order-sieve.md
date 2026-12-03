# 指数随尺度变化时，小乘法阶素数的倒数和

设整数 \(a\ge2, J\ge1\)，\(0<\theta<1/2\)，记 \(L_p=\operatorname{ord}_p(a^J)\)（\(p\nmid a\)）。对 \(Y\ge3\) 和 \(c=(1/2-\theta)/2\)，有一致上界
\[
 \sum_{\substack{p>Y,\ p\nmid a\\ L_p\le p^\theta}}\frac1p
 \ll_{a,\theta} Y^{-2c}+\frac{1+\log\log(3J)}{\log Y}
                     +\frac{\log(2J)}{\sqrt Y\log Y}.                         \tag{1}
\]
因此即使 \(J\) 随 \(N\) 变化，只要 \(J\le N^C\)，\(Y=(\log N)^{12}\) 以上所有小阶素数的倒数和就只有 \(O_{a,\theta,C}(1)\)。这个结论在这里用来保留真正能筛去两个同余类的分裂素数。以下给出从初等乘法阶计数与 Brun–Titchmarsh 不等式推出 (1) 的证明。

取 \(Z\le p<2Z\)。若 \(d_p=\operatorname{ord}_p(a)\le Z^{\theta+c}\)，这些素数全部整除 \(\prod_{j\le Z^{\theta+c}}(a^j-1)\)，其对数至多 \(O_a(Z^{2(\theta+c)})\)。该段倒数和至多 \(O_a(Z^{-2c})\)，因为 \(2(\theta+c)=1-2c\)。其余坏素数有 \(d_p>Z^{\theta+c}\)。由 \(L_p=d_p/(d_p,J)\le(2Z)^\theta\) 及 \(d_p\mid p-1\)，得
\[
   \log\gcd(p-1,J)\ge c\log Z-\theta\log 2.
\]
对充分大的 \(Z\)，坏素数的指示函数因此至多是 \(O_\theta(\log\gcd(p-1,J)/\log Z)\)。

对整数 \(p-1\) 与 \(J\) 的共同素数幂逐个计权，有恒等式
\[
 \log\gcd(p-1,J)=\sum_{\substack{m=\ell^j\mid J,\ j\ge1\\p\equiv1\pmod m}}\log\ell ,
\]
其中 \(\ell\) 只取素数。对 \(m\le\sqrt Z\) 用 Brun–Titchmarsh 不等式，区间 \([Z,2Z)\) 中上述同余类的素数至多 \(O(Z/(\varphi(m)\log Z))\)。对 \(\sqrt Z<m<2Z\)，直接数整数即得 \(O(Z/m)\)；更大的 \(m\) 没有贡献。[Montgomery–Vaughan 定理 2，式 (1.10)](https://personal.science.psu.edu/rcv4/personal/Publications/large_sieve.pdf)

全部素数幂的权重满足
\[
 \sum_{\ell^j\mid J,\ j\ge1}\frac{\log\ell}{\varphi(\ell^j)}
  \le\sum_{\ell\mid J}\frac{\ell\log\ell}{(\ell-1)^2}
  \ll 1+\log\log(3J),\qquad
 \sum_{\ell^j\mid J,\ j\ge1}\log\ell=\log J.
\]
对第一项，\(\ell\le (\log(3J))^2\) 用切比雪夫估计经分部求和所得的 \(\sum_{\ell\le x}(\log\ell)/\ell\ll1+\log x\)，其余用 \(\sum_{\ell\mid J}\log\ell\le\log J\)。故一段上的坏素数倒数和至多
\[
  O_{a,\theta}\left(Z^{-2c}+
       \frac{1+\log\log(3J)}{(\log Z)^2}
         +\frac{\log(2J)}{\sqrt Z\log Z}\right).
\]
对 \(Z=2^j Y\) 几何分段。中项用 \(\sum_{j\ge0}(\log Y+j\log 2)^{-2}\ll1/\log Y\)，另外两项直接作几何求和，便得 (1)。小 \(Z\) 的有限常数可以吸收。这一步只需对素数幂求和，避免估计 \(J\) 的所有约数的个数。

### 应用于二次范数的两个根

在[原表的整数延拓](prime-window-ramp-factors.md)中取 \(a=10,\ J=qsd\)，\(T=10^J\)，\(J\le N^{O(1)}\)，\(b\mid (10^s-1)^2\)。所有 \(p\mid b\) 都满足 \(L_p=1\)，因而已计入 (1)。取 \(\theta=1/6,\ Y=(\log N)^{12}\)。在 \(\log\lambda\le k^2\) 的表上，非零参数满足 \(\log(2+|qe|)\ll k^2\)。故 \(p>Y\) 中整除 \(10qe\) 的素数的倒数和也是 \(O(1)\)。

长度 \(N^\varepsilon\le X\le r\) 的表使用 \(Y<p\le X^\alpha\) 的好分裂素数，\(\varepsilon>0\) 固定，\(\alpha>0\) 为双根筛中足够小的绝对常数。等差数列 Mertens 定理用于 \(1,7\bmod8\)，再删除倒数和有界的坏素数，得到
\[
  \prod_{\substack{Y<p\le X^\alpha\\p\ \mathrm{good,split}}}(1-2/p)
     \ll_\varepsilon \frac{\log Y}{\log X}
     \ll_\varepsilon\frac{\log k}{k}.
\]
两类分裂素数的密度和为半，局部筛密度为 \(2/p\)，故乘积中的指数为一。[Williams 的等差数列 Mertens 定理](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

以两个平方根所禁的两个类做 Selberg 上界筛。在 \(Q_n=0\bmod p\) 的指数类暂时增设的一个额外禁类损失 \(O(XY^{-1/6}+X^\alpha)\)；平方权余项为 \(O(X^{2/5})\)。两项均为 \(O_\varepsilon(X\log k/k)\)。因此即使参数逐表改变，原表中范数大于 \(X^\alpha\) 的素数行至多为
\[
                             O_\varepsilon(X\log k/k).                        \tag{2}
\]
真内点的范数 \(\gg 10^{qt}/N\) 自动大于筛限。[局部禁根、交集密度与平方权](prime-window-ramp-factors.md) · [填入时间空档后的全块计数](prime-window-block-period-height.md)

[加权阈值、von Mangoldt 展开及大模数贡献的 Lean 证明](Formal/DecimalBlocks/PrimeWindowDivisorTail.lean)
