# 假如前 34 个倍数只有有限个 7，尾部的 2 要出现多少次？

假设 $m\sqrt2$ 对每个 $1\le m\le34$ 都只出现有限个 7。[34 倍的等价刻画](single-seven.md)给出某个 $t\ge0$，使 $\sqrt2$ 第 $t$ 位之后只有 0 和不相邻的 2。令 $P=\lfloor10^t\sqrt2\rfloor$，$A$ 为从此处重新编号的数字 2 的位置集合，第一位的编号为 1。写 $a(N)=\#(A\cap[1,N])$。

**每个前缀的加强界。** 从固定起点读 $N$ 位，$a(N)\ge\sqrt{19.6389N}-O_t(1)$。由于第 35 至 39 倍的数字 7 与这些孤立 2 逐位对应，这五个倍数各自的前 $N$ 个小数位也至少有 $\sqrt{19.6389N}-O_t(1)$ 个 7。计数 2 的一步本身允许 2 相邻；不相邻性用于换算成五个倍数中的 7。[平方窗口与有限 Fourier 证书](binary-sqrt2-fourier-liminf.md)

**早先的进位下界与上极限界。** 尾部的数字 2 满足
$$
\liminf_{N\to\infty}\frac{a(N)}{\sqrt N}\ge\sqrt{18},
\qquad
\limsup_{N\to\infty}\frac{a(N)}{\sqrt N}\ge\sqrt{72/\pi}.
$$
这两个界排除了例如 $A$ 被四个平移的正平方数集及一个有限集覆盖的情形。进一步考察 $A+A$ 的密度，可以排除任意固定有限个这样的平移。[和集密度证明](sumset34.md)

前 34 个倍数若各自只出现有限个 7，第 35 至第 39 个倍数就各自满足同样的两个计数下界。原因是 $2m$ 依次为 $70,72,74,76,78$，其十位都是 7。尾部数字 2 的间距至少为 2，这些两位数互不重叠。于是从充分靠后的位置起，五个倍数中的 7 都恰好出现在原数一个 2 的前一位。34 倍是否足够仍未解决。[Lean 的同步定理](Formal/DecimalBlocks/ThirtyFourMultiples.lean) · [Lean 的 $\sqrt{18}$ 计数下界](Formal/DecimalBlocks/ThirtyFourCounts.lean)

## 正整数进位及其奇偶性

归一化尾数 $z=(10^t\sqrt2-P)/2=\sum_{i\in A}10^{-i}$。令
$$
r_j=\#\{(i,l)\in A^2:i+l=j\},\quad
c_j=r_j+P\mathbf1_A(j),\qquad
W=z^2+Pz=\frac{2\cdot10^{2t}-P^2}{4}.
$$
绝对收敛的级数相乘给出 $W=\sum_{j\ge1}c_j10^{-j}$。$100W$ 为整数。对 $n\ge2$ 定义
$$
C_n=\sum_{h\ge1}c_{n+h}10^{-h}
    =10^n W-\sum_{j\le n}c_j10^{n-j}.
$$
$C_n$ 是整数，又因为 $z$ 无理而 $A$ 无穷，右尾严格为正。故 $C_n\ge1$。对于 $n\ge3$，
$$
10C_{n-1}=c_n+C_n.
$$
令 $E=A\cup\{2i:i\in A\}$。在 $n\notin E$ 时，线性项消失，$(i,l)$ 与 $(l,i)$ 配对，且没有对角项。因此 $c_n$ 是偶数，$C_n$ 也为偶数，故 $C_n\ge2$。另外，$r_{n+h}\le a(n+h)\le a(n)+h$，故
$$
C_n\le\frac{a(n)+P}{9}+\frac{10}{81}.
$$
常数 $10/81$ 来自 $\sum_{h\ge1} h10^{-h}$。

## 没有两处 2 的位置相加等于目标时要付出的代价

记 $H(N)$ 为 $4\le n<N$ 中不属于 $A\cup(A+A)$ 的整数个数。因 $P\ge1$，这正是 $c_n=0$ 的位置。对 $N\ge4$，有有限不等式
$$
a(N)^2+(P+199)a(N)+P+1
    \ \ge\ 18(N-4)+162H(N).                                      \tag{1}
$$
证明中，通常的底线是 $C_n\ge2-\mathbf1_E(n)$。若 $c_n=0$，则 $C_n=10 C_{n-1}$，只要 $n-1\notin E$，底线就提高到 20。因此逐项有
$$
C_n+\mathbf1_E(n)+10\mathbf1_E(n-1)
   \ \ge\ 2+18\mathbf1_{\{c_n=0\}} \quad (n\ge4).
$$
对 $4\le n<N$ 求和，用 $\#(E\cap[1,N])\le2a(N)$。另一方面，
$$
\sum_{n=4}^{N} c_n =10 C_3+9\sum_{n=4}^{N-1} C_n-C_N,
\qquad \sum_{n\le N}c_n\le a(N)^2+Pa(N).
$$
代入 $C_N$ 的上界并向上放宽系数，就得到 (1)。[有限进位预算](Formal/DecimalBlocks/SparseCarry.lean)核验了有序数对的奇偶性和 $162H$ 项。[实数卷积证明](Formal/DecimalBlocks/SparseCarryReal.lean)从 $2z+P=10^t\sqrt2$、$z$ 的 0/1 级数表示及其无穷支撑出发，构造真实正整数进位并推出 (1)。Lean 中输入的区间长度参数是此处的 $N-4$，末项只需使用 $C_N\le a(N)+P+1$。数位不相邻用于将计数移交给第 35 倍，平方的计数证明本身只用 0/1 支撑。

不等式 (1) 给出第一个渐近常数：若 $a(N)/\sqrt N$ 沿某子列有界，将 (1) 除以 $N$ 后一次项消失，留下的下界为 18。另外，若 $(n,n+L]$ 整段与 $A\cup(A+A)$ 不相交，则连续用 $C_j=10C_{j-1}$ 得出
$$
10^L\le C_{n+L}\le\frac{a(n+L)+P}{9}+\frac{10}{81}\qquad(n\ge2).
$$
因此位置和与单个位置合在一起，不能有超出这个对数界的共同空档。

## 对无穷多个前缀的更强常数

令 $S(N)=\#\{(i,l)\in A^2:i+l\le N\}$。上面的推导在末步把 $S(N)$ 放宽成 $a(N)^2$；保留它得到
$$
S(N)+(P+199)a(N)+P+1\ge18(N-4)+162H(N).
$$
设 $D=\limsup a(N)/\sqrt N<\infty$。对任意 $d>D$，有常数 $K$ 使所有实数 $u\ge0$ 满足 $a(u)\le d\sqrt u+K$，其中 $a(u)=a(\lfloor u\rfloor)$。于是
$$
S(N)=\sum_{i\in A,\ i\le N}a(N-i)
\le d\sum_{i\in A,\ i\le N}\sqrt{N-i}+K a(N).
$$
将平方根写成积分后交换有限和与积分，
$$
\sum_{i\in A,\ i\le N}\sqrt{N-i}
=\int_0^N\frac{a(s)}{2\sqrt{N-s}}\,ds
\le \frac{\pi d}{4}N+K\sqrt N.
$$
所以 $18\le\liminf S(N)/N\le\limsup S(N)/N\le\pi d^2/4$。让 $d\downarrow D$ 即得 $D\ge\sqrt{72/\pi}$。当 $D=+\infty$ 时结论自动成立。

非负卷积和进位法可追溯到 Bailey、Borwein、Crandall、Pomerance 对二进制代数数的研究。Vandehey 用二进制平方系数的奇偶性改善了 $\sqrt2$ 的非零位下界。Dubickas 证明了一般的受限和集不等式，其中的 $4/\pi$ 因子正是上面的积分常数，并把它应用于平方根的二进制数位。本节把此方法用于假设中的十进制 $0,2$ 尾部及第 35 倍的命中计数。[BBCP 原论文](https://doi.org/10.5802/jtnb.457) · [Vandehey 作者预印本](https://arxiv.org/abs/1711.01722) · [Dubickas 2019，定理 1 和 3](https://doi.org/10.2298/AADM180720014D)
