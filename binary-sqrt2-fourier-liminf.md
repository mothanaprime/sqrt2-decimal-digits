# 二进制根号 2 的前 N 位至少含有多少个 1？

令 $a(N)$ 为 $\sqrt2$ 的前 $N$ 个二进制**小数位**中 1 的数量。对每个 $N\ge1$ 有
$$
 a(N)\ \ge\ \sqrt{2.1821\,N}-10 . \tag{1}
$$
对真实 $\sqrt2$ 的十进制小数，前 $N$ 位的**数位和**满足 $S_{10}(N)\ge\sqrt{19.6389\,N}-30$。若从固定第 $L$ 位以后只写 0 和 2，则该尾部前 $N$ 位中数字 2 的**个数**也满足 $a_L(N)\ge\sqrt{19.6389\,N}-O_L(1)$。后文分别证明这两种量词。

对原数的前两项还可精确消去减数。保留下文有理主系数的余量，配合整数平方根认证的八个实际前缀，可得 $a(N)^2\ge2.1821N$ 从 $N=16$ 起成立，$S_{10}(N)^2\ge19.6389N$ 从 $N=3$ 起成立。二进制的小长度例外恰为 $1,\ldots,6$ 和 $8,\ldots,15$，十进制为 $1,2$。十进补数 $9N-S_{10}(N)$ 的有限余项还涉及零进位。[全部有限例外与见证](sqrt2-prefix-exceptions.md) · [补数的有效估计](decimal-complement-zero-carries.md)

## 平方进位在每个窗口内给出多少位置对？

把整数位 1 放在位置 0，令 $d_j$ 为各位数字，$c_s=\sum_{i+j=s}d_i d_j$，均取非负下标。平方等于 2，所以
$$
 T_j=\sum_{h\ge1}c_{j+h}2^{-h}
     =2^{j+1}-\sum_{s=0}^j c_s2^{j-s}
$$
是正整数，且 $2T_{j-1}=c_j+T_j$。正性来自无限多个非零位。配对 $(i,k)$ 与 $(k,i)$ 可见 $c_j$ 仅会在 $j=2i,\ d_i=1$ 时为奇数。于是 $T_j\ge2$，至多在这些位置例外，包括 $T_0=1$。由于 $c_{V+h}\le 1+a(V)+h$，另有 $T_V\le a(V)+3$。

对整数 $0\le U\le V\le N$，求和得 $\sum_{s=U+1}^V c_s=\sum_{j=U}^{V-1}T_j+T_U-T_V$。该窗口有至多 $1+a(V)$ 个例外进位。再删去使用整数位的至多 $2a(V)$ 个有序对。令 $A_N=\{1\le i\le N:d_i=1\}$，则
$$
 \#\{(i,j)\in A_N^2:U<i+j\le V\}\ \ge\ 2(V-U)-4a(N)-4. \tag{2}
$$
这一步保留重数，即同一个和值的不同表示分别计数。[Vandehey 的平方进位方法](https://math.colgate.edu/~integers/s30/s30.pdf#page=2)

定义 $\nu=(2N)^{-1/2}\sum_{i\in A_N}\delta_{i/N}$、$\lambda=\nu*\nu$，记 $U_0=\mathbf1_{[0,1]}\,dx$，$E=\lambda-U_0$，$\epsilon=E([0,2])=a(N)^2/(2N)-1$。对 $[0,1]$ 中的任意区间 $I$，把两端向内取到整数格，最多损失两个格长。(2) 给出
$$
 \lambda(I)\ge |I|-\eta,\qquad \eta=(2a(N)+4)/N. \tag{3}
$$
有限前缀上的 $E$ 可以有负部。若 $f$ 在 $[0,2]$ 上非负，且每个超水平集 $\{s\in[0,1]: f(s)>t\}$ 至多有 $J$ 个区间分量，逐层积分 (3) 得
$$
 \int f\,dE\ \ge\ -J\|f\|_\infty\eta. \tag{4}
$$
$[0,1]$ 外的质量来自正测度 $\lambda$。(3) 也说明，在 $a(N)=O(\sqrt N)$ 的子列上，对 $\nu$ 取弱极限后，其自卷积支配 $U_0$。以下直接使用 (4) 保留有限误差。

## 如何用奇偶频率测试同一前缀？

取 $w(\theta)=h_0+\sum_{j=1}^d h_j\cos(j\theta)\ge0$，对所有奇数 $j$ 取 $|b_j|\le h_j$。令 $F(\theta)=\sum_{j\ {\rm odd}} b_j\sin(j\theta)$，并取 $G\ge\|F\|_\infty$。记 $\phi_j=\int e^{i\pi jx}\,d\nu(x)$，因而 $\int e^{i\pi js}\,d\lambda(s)=\phi_j^2$。对正偶数 $j$，$U_0$ 的这个傅里叶系数为零。在 (4) 中取 $1-\cos(\pi js+\alpha)$，令相位使余弦积分等于 $|\phi_j^2|$，得
$$
 |\phi_j|^2\le \epsilon+2(j+1)\eta .
$$
这里超水平集至多有 $j+1$ 个分量。奇频则满足 $h_j|\phi_j|^2\ge b_j\operatorname{Im}(\phi_j^2)$。相加并对非负测试 $G+F(\pi s)$ 用 (4)，得到
$$
 \sum_{j\ {\rm odd}}h_j|\phi_j|^2
 \ \ge\ \frac2\pi\sum_{j\ {\rm odd}}\frac{b_j}{j}
       -G\epsilon-2(2d+1)G\eta. \tag{5}
$$
次数至多 $d$ 的三角多项式在一周期中穿过指定水平至多 $2d$ 次，常函数直接处理。

另一方面，$\iint w(\pi(x-y)-\pi)d\nu(x)d\nu(y)\ge0$ 给出
$$
 \sum_{j\ {\rm odd}}h_j|\phi_j|^2
 \le h_0(1+\epsilon)+\sum_{j>0\ {\rm even}}h_j^+|\phi_j|^2,\qquad h_j^+=\max(h_j,0).
$$
令 $D=h_0+\sum_{j>0\ {\rm even}}h_j^++G$，$K=2(2d+1)G+\sum_{j>0\ {\rm even}}2(j+1)h_j^+$。与 (5) 合并后，
$$
 1+\epsilon\ \ge\ 1+
 \frac{(2/\pi)\sum_{j\ {\rm odd}} b_j/j-h_0}{D}-\frac KD\eta. \tag{6}
$$
该比较沿用有限二阶加法基研究中的奇偶频率方法。这里以平方进位提供的区间平均 (3) 为输入，允许单个整数没有表示。[Yu 的有限加法基论文](https://doi.org/10.1016/j.jnt.2015.04.007)

## 整数系数及全区间的符号核验

取 $d=30$、$G=346940$。按下标 $0,\ldots,30$ 排列的 $h_j$ 为

~~~text
139250 267503 236952 192999 143950 97959 61060 36052 22467 17448
17104 17862 17393 14922 10953 6634 3074 871 0 0 301 503 475 296
107 0 -20 0 17 15 6
~~~

奇数下标有 $b_j=h_j$，仅 $b_{29}=-15$ 取相反号。为证 $w\ge0$ 及 $G\pm F\ge0$，用第一类切比雪夫多项式 $T_j$ 替换 $\cos j\theta=T_j(\cos\theta)$ 及 $\sin j\theta=(-1)^{(j-1)/2}T_j(\sin\theta)$（$j$ 为奇数）。对这三个整系数多项式将自变量代为 $2t-1$。若幂基系数为 $p_j$，则 $[0,1]$ 上其次数 $d$ 的 Bernstein 系数是 $\sum_{j\le k} p_j\binom{k}{j}/\binom{d}{j}$。将系数作 de Casteljau 中点细分，直到每个子区间的所有系数都非负。Bernstein 基函数在该区间均非负，故这一有限运算证明整个闭区间的符号。

标准库 Python 脚本以整数完成细分。三个多项式各需 10、7、7 个终端区间，最深为 6、5、5 层。用 $\pi<355/113$ 及正的 $\sum b_j/j$，式 (6) 右边去掉误差后再乘 2，严格大于
$$
 \frac{43966056087446806}{20147838920734525}>2.1821,\qquad D=1000049 .
$$
为保留较小的有限误差，可在 (4) 中对每个水平分别数区间分量。对非负三角多项式 $f$，各水平的分量数积分为 $f(0)+\int_0^1(f')_+\,ds$。确实，除有限个临界值及端点值外，每个分量要么始于左端，要么始于一次向上穿越。若 $f(0)=f(1)$，该积分等于 $f(0)+\frac12\int_0^1|f'|$。偶频测试的此项至多 $j+2$。对 $G+F(\pi s)$，由余弦正交与 Cauchy–Schwarz，此项至多 $G+\frac{\pi}{2\sqrt2}\sqrt{\sum_{j\ {\rm odd}} j^2 b_j^2}$。因此在 (6) 可用
$$
 K'=\sum_{j>0\ {\rm even}}(j+2)h_j^+ +G+
 \frac{\pi}{2\sqrt2}\sqrt{\sum_{j\ {\rm odd}}j^2 b_j^2}
$$
替代 $K$。首项为 $3225494$，根号内为 $821556507490$，用 $\pi/(2\sqrt2)<9/8$ 得 $K'/D<5$。乘回 $2N$ 后有 $a(N)^2\ge 2.1821N-20a(N)-40$，从而 $(a(N)+10)^2\ge2.1821N$。这证明 (1)。系数的初选使用数值优化，最终不等式只需上述整数运算。[运行核验的 Python 脚本](binary_sqrt2_fourier_check.py)

## 任意偶数进制中的平方根数位和

取任意偶数进制 $b\ge2$ 和正的非平方整数 $m$，写 $\sqrt m=P+\sum_{i\ge1}d_i b^{-i}$，$P=\lfloor\sqrt m\rfloor\ge1$，$S=\sum_{i=1}^N d_i$。记 $r_s=\sum_{i+j=s,\ i,j>0}d_i d_j$。正指标系数为 $c_s=r_s+2P d_s$，全和为整数 $m-P^2$。平方进位仍为正整数。$b$ 是偶数，所以 $T_0$ 以外的奇进位只会出现在 $2i$ 且 $d_i$ 为奇数的位置。对 $V\le N$，$r_{V+h}\le(b-1)(S+(b-1)h)$，从几何级数得 $1\le T_V\le S+b+2P$。对 $bT_{s-1}=c_s+T_s$ 求和得
$$
 \sum_{U<s\le V}r_s\ge 2(b-1)(V-U)
  -(b-1)(S+1)-(S+b+2P-1)-2PS .
$$
不等式右侧减掉的三项依次来自例外进位、两个端点及线性项。记 $\kappa=2(b-1)$，改用 $\nu=(\kappa N)^{-1/2}\sum_{1\le i\le N}d_i\delta_{i/N}$。连同两端向内取整损失的 $2\kappa$，这给 (3) 的 $\eta=((b+2P)S+6b+2P-6)/(\kappa N)$。由 (6) 和 $K'/D<5$ 得
$$
 S^2\ge 2.1821(b-1)N -5\big((b+2P)S+6b+2P-6\big).
$$
令 $x=b+2P\ge4$，则 $6b+2P-6\le6x-6\le5x^2/4$。配方得到对 $b,m,N$ 同时成立的界
$$
 S\ \ge\ \sqrt{2.1821(b-1)N}-\tfrac52(b+2P). \tag{7}
$$
取 $m=2,b=10$ 就得到真实十进制数位和的结论。取 $b=2$ 则给任一 $\sqrt m$ 具有显式减数 $5(P+1)$ 的二进制界。合作稿用三个分段线性函数给出二进下极限的另一证明，并在一般代数次数下处理数位和的极限测度。[分段线性方法](binary-square-root-convolution.md) · [一般次数及补数的下极限](algebraic-digit-convolution-limits.md)

## 十进制二元尾部与文献数值的适用范围

若固定十进尾部仅含 0、2，已有的平方进位估计把 (2) 的主项换成 $18(V-U)$，误差为 $O_L(1+a_L(N))$。归一化改为 $(18N)^{-1/2}$，裁掉最前面至多三位造成的区间长度损失为 $O(1/N)$。于是 (3)–(6) 全部适用，平方系数为 $9\cdot2.1821=19.6389$，完成平方即得开头所述条件结论。该输入不要求 2 彼此孤立。Lean 已检查本处引用的十进有限窗口定理。本文二进窗口与傅里叶不等式使用上述书面证明，三角多项式的符号另有整数程序核验。[十进窗口式 (4)](residue-carry.md) · [十进窗口的 Lean 定理](Formal/DecimalBlocks/ResidueCarry.lean)

Vandehey 2018 年发表的二进制下界给出 $\liminf a(N)^2/N\ge2$。他在 2021 年 5 月的讲义第 11 页把 $2.119$ 列在同一个全前缀问题下，标为未发表并加问号。Dubickas 的 $8/\pi$ 适用于上极限。本文给出 (1) 的独立可复算推导，文献核查未确定这一数值的优先权。[Vandehey 论文](https://math.colgate.edu/~integers/s30/s30.pdf) · [Vandehey 讲义第 11 页](https://www.irif.fr/~numeration/uploads/Main/vandehey_2010518.pdf#page=11) · [Dubickas 论文](https://doi.org/10.2298/AADM180720014D)
