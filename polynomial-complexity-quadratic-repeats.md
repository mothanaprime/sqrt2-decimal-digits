# 多项式词复杂度假设下，重复块的二次范数要用多少素数

令 $x=\sqrt 2$，$b=10$，$A_i=\lfloor b^i x\rfloor$。若长 $k$ 的同一字串出现在 $i+1$ 和 $j+1$，其中 $j=i+d>i$，则
$$
 Q=b^i(b^d-1),\quad u=A_j-A_i,\quad |Qx-u|<b^{-k}.
$$
因为两处小数部分落在同一个宽 $b^{-k}$ 的词柱。二次范数 $D=u^2-2Q^2$ 是非零整数，于是 $1\le |D|\ll b^{j-k}$。这仅给 $k\le j+O(1)$。若前 $p(k)+1$ 个起点才保证第一次重复，$p(k)=O(k^a)$、$a>1$ 时仍允许 $j\asymp k^a$。整值范数在这个位置尺度远未逼近零。[Lean 的实际重复块逼近](Formal/DecimalBlocks/ShortLagShallow.lean)

## 一个同时控制全部滞后的定理

任取有限个有理素数的集合 $S$。设 $\mathcal D(S)$ 为所有正整数 $d$，使某个 $i\ge0$、$u\in\mathbb Z$ 满足
$$
 |u^2-2b^{2i}(b^d-1)^2|\quad\text{的全部素因子属于 }S .
$$
这里包括绝对值为 1 的情形。存在绝对常数 $C$ 使
$$
 |\mathcal D(S)|\le\exp(C(1+|S|)).
$$
这同时允许任意起点和分子，常数与 $S$ 中最大素数的取值无关。

取 $K=\mathbb Q(\sqrt2)$、$T=b^d$，置 $z=u+\sqrt2 Q$、$w=z/b^i$，用横线表示二次共轭。若 $|D|$ 是 $S$-光滑数，则 $z,\bar z$ 的主理想只在 $S$ 上方有非零赋值。故 $w$ 属于 $S\cup\{2,5\}$ 上方素位的单位群 $E$。考虑子群
$$
 \Gamma=\{(w,\bar w,b^d): w\in E,\ d\in\mathbb Z\}\subset(K^\times)^3 .
$$
$K$ 有两个实位，每个有理素数至多有两个上方素理想，故由 $S$-单位定理 $\operatorname{rank}\Gamma\le 2|S|+6$。实际每一行给出
$$
 -\frac{w}{2\sqrt2}+\frac{\bar w}{2\sqrt2}+T=1.
$$
任一单项皆非零；前两项之和为 $1-T\ne0$。若第一项和末项相消，将 $w=u/b^i+(T-1)\sqrt2$ 代入得 $u/b^i=(T+1)\sqrt2$。若第二项和末项相消，得 $u/b^i=-(T+1)\sqrt2$。这两式均与左侧有理矛盾。所以每行都给出非退化解。Evertse–Schlickewei–Schmidt 定理 1.1 对三项方程给出解数至多 $\exp(18^9(\operatorname{rank}\Gamma+1))$。第三坐标恢复 $d$，遂得结论。不同 $i$ 可能给出同一归一解，定理只计不同滞后。[Evertse–Schlickewei–Schmidt 原论文](https://annals.math.princeton.edu/2002/155-3/p04) · [Lean 已核验归一方程及全部非退化条件](Formal/DecimalBlocks/QuadraticRepeatUnits.lean)

若前 $H$ 个起点的长 $k$ 字块只有 $P$ 种，某个字块出现 $m\ge\lceil H/P\rceil$ 次。取最早一次与其他各次配对，得到 $m-1$ 个不同的正滞后。令 $S$ 为这些实际 Pell 范数的素因子并集，则
$$
 m-1\le \exp(C(1+|S|)).
$$
特别地，若假定 $p(k)\le C_0 k^a$，取 $H=\lceil k^{a+1}\rceil$，可在这段前缀中找到同一个字块的配对族，使范数合并有 $\gg\log k$ 个不同素因子（对充分大 $k$）。这是低复杂度的必要算术条件。要以此排除多项式上界，还需强制重复族中许多范数只使用更小的素数表；重复字块的精度本身没有给出这种集中。

## 取全部配对时要出现哪些素数

设同一 $k$ 位词出现在 $m$ 个不同的起点。任给 $1<M<m$ 且 $r^2\equiv2\pmod M$，给每个起点 $i$ 记下剩余类 $A_i-rb^i\bmod M$。两起点 $i<j$ 必有相同剩余类；相减并平方即得
$$
 M\mid D_{ij},\qquad D_{ij}=(A_j-A_i)^2-2(b^j-b^i)^2\ne0.
$$
各模数可以对应不同配对。单独固定一个模根，令各剩余类的重数为 $m_r$，这些相等标记至少贡献 $\sum_r\binom{m_r}{2}\ge m(m-M)/(2M)$ 对。这里 $M$ 可以是合数。[Lean 的有限模数配对](Formal/DecimalBlocks/QuadraticRepeatUnits.lean)

特别地，每个 $p<m$、$p\equiv1,7\pmod8$ 都整除至少一个实际差范数，且对其每个 $p^e<m$ 同样成立（奇素数的单根可作 Hensel 提升）。由算术级数中的素数定理，$m\to\infty$ 时
$$
 \log\operatorname{lcm}_{i<j}|D_{ij}|\ \ge\ (1/2-o(1))m .
$$
纯组合的模根结论适用于任意不同起点；同词假设的作用，是同时保证被迫承载这些因子的范数都满足 $|D_{ij}|\ll b^{j-k}$。在 $p(k)\ll k^a$ 的假设下，仍取 $H\asymp k^{a+1}$，于是同一出现族的全部差范数至少用到 $\gg k/\log k$ 个底素数。没有得到针对单个范数的指数级整除，$j$ 也仍可能远大于 $k$。[算术级数素数定理及其应用背景](https://pub.math.leidenuniv.nl/~lenstrahw/PUBLICATIONS/1996d/cheb.pdf)

## 有界部分商这条路线的反例

令 $\xi=\sum_{j\ge0}10^{-2^j}$，则 $p_\xi(k)\le 2k$。从第 $s\ge k$ 位起的长 $k$ 窗口内至多含一个 1，因为若其中第一个幂次位置是 $2^r\ge k$，下一个距它至少 $k$；这些窗口共至多有 $k+1$ 种。另外早起点只有 $k-1$ 个。Shallit 的定理 8 给出 $\xi$ 的正部分商全部属于 $\{8,9,10,12\}$。所以 $|\xi-p/q|\gg q^{-2}$ 对所有有理逼近成立。此数是超越数。这个例子同时满足与二次无理数同形的统一常数型逼近下界及线性十进制词复杂度；其连分数的非周期性与实际二次共轭范数是另一层信息。[Shallit，定理 7、8](https://cs.uwaterloo.ca/~shallit/Papers/scf.pdf)
