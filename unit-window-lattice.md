# 真实短向量在分母格的哪些祖先中存活？

取 $K=\mathbb Q(\sqrt2)$、$\mathcal O=\mathbb Z[\sqrt2]$、$\eta=3+2\sqrt2$，对 $m\in\mathbb Z,f\ge1$ 定义
$$ \Lambda_m(f)=\eta^{-m}(\mathbb Z+f\sqrt2\,\mathbb Z). $$
在两实嵌入 $(z,\bar z)$ 上用欧氏范数，记 $\lambda_1,\lambda_2$ 为第一、第二逐次极小值，即圆盘中开始出现一个、两个线性无关格点时的半径。此格的余体积为 $2\sqrt2 f$，在 $\mathcal O$ 中的指数为 $f$。讨论真实的内部完全既约孤立行 $Q=10^i(10^d-1)$、$d=qt$、$P=p+Q\sqrt2$、$D=|N(P)|$ 及其标准平衡元 $\gamma=P\eta^{-m}$。孤立性及平衡条件给
$$ D\asymp Q/N,\quad \|\gamma\|\asymp\sqrt{Q/N},\quad \eta^m\asymp\sqrt{QN}. $$
当 $D$ 为素数，$\gamma$ 生成一个素理想。以下各式同时适用于任意完全既约的孤立行。[实指数窗口](private-prime-sieve.md)

## 唯一最短方向存活至距离约为 N 的祖先

对任意 $v\mid Q$，记 $f=Q/v$，称 $v$ 为由完整格走到祖先格的指数。存在绝对常数 $c,C>0$ 使：

- $v\le cN$ 时，$\pm\gamma$ 是 $\Lambda_m(f)$ 的全部最短向量，且 $\lambda_2/\lambda_1\asymp N/v$；
- $v\ge CN$ 时，$\gamma$ 已经不能给出第一极小值。

取 $s=\eta^{-m},\ r=\eta^{-m}f\sqrt2$，它们是祖先格的基。真实向量 $\gamma=p s+v r$，$(p,v)=1$。所以 $\gamma$ 在祖先格中仍本原。$(s,\gamma)$ 在完整格上构成基，在祖先格中张成指数为 $v$ 的子格。选整数 $u,h$ 满足 $pu-vh=1$，则 $y=h s+u r=(u\gamma-s)/v$ 才给出祖先的基 $(\gamma,y)$。这里 $u\bmod v$ 是 $p^{-1}\bmod v$，$v=1$ 时用唯一剩余类。

任一与 $\gamma$ 无关的祖先向量 $z$ 都有 $|\det(\gamma,z)|\ge2\sqrt2 f$，故 $\|z\|\gg f/\|\gamma\|$。另一方面可向 $y$ 加上整数倍的 $\gamma$，将其沿 $\gamma$ 的投影长度调到 $\le\|\gamma\|/2$，垂直投影长度恰为 $2\sqrt2f/\|\gamma\|$。代入 $v\le cN$ 得第一条及双向的第二极小值估计。对另一方向，格等价于 $\mathcal O$ 中一个模 $f$ 的线性同余。对 $0\le a,b\le\lceil\sqrt f\rceil$ 作鸽笼，有一个非零差 $a+b\sqrt2\in\Lambda_m(f)$，两嵌入的范数为 $O(\sqrt f)$。若 $v\ge CN$ 该长度小于 $\|\gamma\|$。

## 不同滞后的深层格枝不相交

对任意固定 $A>0$，取不同的候选滞后 $d,d'$（可属于不同 $q$），起点任意。其两条**整数导子**祖先集合
$$ \{f:f\mid Q,\ Q/f\le N^A\},\qquad
   \{f:f\mid Q',\ Q'/f\le N^A\} $$
在所有充分大的尺度上不相交。事实上设 $d_*=\max(d,d')$，$g=(d,d')\le d_*/2$。因 $10$ 与两个非十进制因子互素，公共祖先 $f$ 在较大滞后一行的指数至少为
$$
 \frac{10^{d_*}-1}{\gcd(10^{d_*}-1,10^{\min(d,d')}-1)}
 =\frac{10^{d_*}-1}{10^g-1}\ge10^{d_*-g}\ge10^{d_*/2}\gg N^A .
$$
同一 $d$ 的不同孤立起点间距至少为 $k$，其整数导子的比值至少为 $10^k=N$，所以 $v<cN$（取 $c<1$）中的唯一存活段在这些行之间也两两不交。即使各 $m$ 不同，两个格若相等则在 $\mathcal O$ 中的指数 $f$ 一定相等。因此不同的滞后不会因为它们都有指数 $O(N)$ 的唯一最短祖先就发生格重合。[孤立行间距](prime-stride-isolated.md)

## 任意多行的交格只需要每个素数上的两条约束

写 $\eta^n=a_n+b_n\sqrt2$，$n$ 可正可负，$a_{-n}=a_n,b_{-n}=-b_n,b_0=0$。任取非空有限族 $(m_j,f_j)$，则有精确公式
$$
 [\mathcal O:\bigcap_j\Lambda_{m_j}(f_j)]
 =\operatorname{lcm}_{j,h}
     \frac{f_j f_h}{\gcd(f_j,f_h,|b_{m_h-m_j}|)} .                     \tag{1}
$$
右侧允许 $j=h$，此项为 $f_j$。对一对行，另有 $[\mathcal O:\Lambda_{m_j}(f_j)+\Lambda_{m_h}(f_h)]=\gcd(f_j,f_h,|b_{m_h-m_j}|)$。

证明先固定一个素数 $l$，置 $e_j=v_l(f_j)$，选 $j_0$ 使 $e=e_{j_0}$ 最大。乘以单位 $\eta^{m_{j_0}}$ 改变整数基，各向量的新坐标记为 $x,y$。基准行给 $l^e\mid y$，第 $h$ 行的条件成为
$$ l^{e_h}\mid b_{m_h-m_{j_0}} x+a_{m_h-m_{j_0}}y
 \quad\Longleftrightarrow\quad
 l^{(e_h-v_l(b_{m_h-m_{j_0}}))_+}\mid x . $$
约定 $v_l(0)=+\infty$。取全部 $h$ 的最大余指数 $T$，得到精确的局部对角格 $l^T\mathbb Z_l\oplus l^e\mathbb Z_l$，无需使用除了 $j_0$ 和任一个取到 $T$ 的行以外的约束。在两行情况下，局部指数的对数为 $e+e_h-\min(e,e_h,v_l(b_{m_h-m_{j_0}}))$。全族的局部指数因而等于所有两行指数的最大值。逐素数相乘得 (1)；两格和的公式由 $[\mathcal O:L_1\cap L_2][\mathcal O:L_1+L_2]=[\mathcal O:L_1][\mathcal O:L_2]$ 得到。

例如各行的公共十进制层为 $10^I$。若有两个不同指数相差 $h$，由精确的 Pell 估值，$\gcd(10^I,|b_h|)\le10|h|$：二进估值为 $1+v_2(h)$，五进估值在 $3\mid h$ 时为 $1+v_5(h)$，否则为零。因此所有行在这一共同层的交指数介于 $10^{2I}/(10|h|)$ 与 $10^{2I}$ 之间。沿真实短窗有 $|h|=O(N)$。在 2、5 处，增加额外素数行至多填满余下的多项式因子；原行真实范数分别为素数对此秩二公式没有影响。[Pell 估值](prime-stride-arithmetic.md)

## 只保留实际素理想的向量，短方向会一直存活

设一行 $D=\ell$ 为素数，$\mathfrak p=(\gamma)=(P)$ 是范数 $\ell$ 的素理想。在每个祖先 $f\mid Q$ 恰有
$$
          \Lambda_m(f)\cap\mathfrak p
                   =\gamma(\mathbb Z+f\sqrt2\,\mathbb Z).              \tag{4}
$$
因为 $\gamma w$ 乘以 $\eta^m$ 后成为 $Pw$，其中 $w=x+y\sqrt2\in\mathcal O$。其根号系数为 $py+Qx$；由 $f\mid Q$ 且 $(p,f)=1$，被 $f$ 整除等价于 $f\mid y$。平衡的 $\gamma$ 在两实坐标上放缩的绝对值均与 $\sqrt\ell$ 同阶。因此加上指定素理想后，第一极小为 $\asymp\sqrt\ell$，第二极小为 $\asymp f\sqrt\ell$；只要 $f$ 超过绝对常数，$\pm\gamma$ 即是全部最短向量。这条方向可以一直存活到公共 $f=10^q-1$，即使这时未筛素理想的祖先格早已出现更短的方向。

实际上，若 $\mathfrak a$ 是 $(\gamma)$ 的任一理想因子（即 $\gamma\in\mathfrak a$），$L=N\mathfrak a$，则上述转折指数从 $v\asymp N$ 精确地改为 **$v\asymp NL$**，仍允许绝对常数倍。因 $L\mid D$ 和 $(D,Q)=1$，有 $(L,f)=1$；筛后的祖先格指数正好为 $fL=QL/v$。$\gamma$ 作为 $\mathcal O$ 中的本原向量，在此子格中也本原，故可扩充为其整数基。沿用面积和投影证明，在 $v\le cNL$ 时 $\pm\gamma$ 唯一最短且 $\lambda_2/\lambda_1\asymp NL/v$。若 $v\ge CNL$（仅当此种 $Q$ 的因子存在），在 $O(\sqrt{fL})$ 边长的整数系数正方形内按此子格的 $fL$ 个陪集作鸽笼，即有向量严格短于 $\gamma$。因此若仅指定占范数一部分的私有素理想，保证的存活深度也会按其范数 $L$ 等比例增加。

对一批具有不同真实素数范数 $\ell_j$ 的晚行（例如 $i_j\ge2H$），每个 $\ell_j\gg10^{i_j}/N>10^H$，而所有非十进制因子均小于 $10^H$，且 $2,5\nmid\ell_j$。因此 $\prod_j\ell_j$ 与所有 $f_h\mid Q_h$ 互素。令 $L=\bigcap_j\Lambda_{m_j}(f_j)$，则恰有
$$
 [\mathcal O:\bigcap_j(\Lambda_{m_j}(f_j)\cap\mathfrak p_j)]
              =[\mathcal O:L]\prod_j\ell_j .                         \tag{5}
$$
事实上 $\mathcal O/\mathfrak p_j$ 有 $\ell_j$ 个元素，不同的素理想两两互素，由中国剩余定理有 $[\mathcal O:\cap_j\mathfrak p_j]=\prod_j\ell_j$。$[\mathcal O:L]$ 的素因子只有来自各 $f_h$ 的那些。两个互素指数的子群之和是全群，交的指数是两指数之积。

若取所有 $Q_j$ 的一个共同祖先 $f$，甚至有格的精确等式
$$
    \bigcap_j(\Lambda_{m_j}(f)\cap\mathfrak p_j)
                  =(\prod_j P_j)\cdot\bigcap_j\Lambda_{m_j}(f).
$$
模 $f\mathcal O$，乘以 $\prod_j P_j$ 就是乘可逆的整数 $\prod_j p_j$，故同时保持每一行的标量条件。另一方面 $\cap_j\mathfrak p_j=(\prod_j P_j)$。这说明指定私有素理想如何显著改变各行的逐次极小值，也给出它们如何以乘积形式进入公共交格；它没有给同组所能容纳的私有素理想数规定上限。

## 越过临界层以后，第一极小具体由哪些数字决定？

有两边常数绝对一致的公式
$$
 \frac{\lambda_1(\Lambda_m(Q/v))}{\sqrt{Q/N}}
 \asymp\frac1v\min_{(a,b)\ne(0,0),\ a+p b\equiv0\bmod v}
                  \max(N|a|,|b|).                                      \tag{2}
$$
因为任一祖先向量 $x s+y r$ 可唯一写成 $(a s+b\gamma)/v$，其中 $b=y$, $a=vx-py$。两嵌入中 $\|s\|\asymp\sqrt{QN}$，而 $|\det(s,\gamma)|=2\sqrt2 Q$；故单位化后的两方向夹角正弦有绝对正下界。固定这两个方向作坐标时，线性组合范数一致等价于两个分量范数的最大值，得到 (2)。右侧可只用 $p\bmod v$ 计算。

当 $v=10^j\ge N$，可算出小极小值的**全部可用剩余类**在环境单位类里的数量。令 $Y\ge2$、$A=\sqrt{v/N}/Y$、$B=\sqrt{vN}/Y$，定义 $\mathcal R$ 为使 $a+p b\equiv0\bmod v$ 有非零解且 $|a|\le A,|b|\le B$ 的单位剩余类 $p\bmod v$。若 $A<1$ 则 $\mathcal R$ 为空；否则
$$
                        |\mathcal R|\asymp v/Y^2                       \tag{3}
$$
（$N$ 充分大，常数绝对）。由 (2) 这对应于 $\lambda_1$ 比 $\sqrt{Q/v}$ 再小因子 $Y$，允许在 $Y$ 旁加绝对常数倍。

由于 $B<v$ 且 $p$ 为单位，非零解的两坐标均不为零。上界按 $g=(b,v)=(a,v)$ 分组。固定 $a,b$ 后同余式在模 $v$ 下最多容许 $g$ 个 $p$，故总数 $\ll AB\sum_{g\mid v}1/g\le (5/2)O(AB)$。下界只用正的 $a,b$，两者同 $10$ 互素且彼此互素。此时每对唯一给一个单位剩余类；两对若碰撞，$v\mid ab'-a'b$，而其绝对值至多 $AB=v/Y^2<v$，所以原始两对相同。这样的格点有 $\gg AB$ 个：只取 $a,b\equiv1\bmod10$，共 $AB/100+O(A+B)$ 个。再排除公因数 $d\ge2$，因 $d$ 与 10 互素，至多去掉
$$
  (AB/100)\sum_{d\ge2}d^{-2}+O((A+B)\log(2A)+A)
$$
个，其中 $\sum_{d\ge2}d^{-2}<1$。利用 $B\ge A$，在 $A$ 充分大时误差占 $AB$ 的比例至多 $O(\log(2A)/A)$，小于剩余主项的一半；余下有界的 $A\ge1$ 用 $a=1$ 即可。于是 (3) 成立。

例如 $v=N^2$、$1\ll Y\le\sqrt N$ 时，这样的单位类比例为 $\asymp Y^{-2}$，由分子末 $2k$ 位确定。式 (3) 是对所有环境剩余类计数。真实素数范数的分子残数是否按这个比例分布仍缺少估计。树枝在唯一方向存活的深层已互相错开；越过临界层后要利用的数据是像 (2) 这样的分子同余，以及它怎样跨时间、跨滞后相关。

若 $D$ 是素数，还可把上述筛条件投到有理素数的剩余类：有号范数 $F=p^2-2Q^2\equiv p^2\bmod v$。在 $v=10^j$、$j\ge3$ 上，一个单位平方至多有 8 个平方根：模 $2^j$ 至多 4 个，模 $5^j$ 至多 2 个。因此 $\{p^2\bmod v:p\in\mathcal R\}$ 也有 $\asymp v/Y^2$ 个元素，实际行的有号范数必在此集合。只知道某一个平方根在 $\mathcal R$ 不能判定真实分子取到的是该平方根。

## 在真实分子上复算末位条件

取 $v=N^2$，在前 $N$ 个位置的所有候选公步长上穷举真实的完全既约孤立行。下表按 (2) 右侧的整数最小化直接判定 $p\bmod v\in\mathcal R$（对应 (3) 定义的精确矩形），保留 $i\ge2k$。所列五个尺度全部目标行均满足这个时间条件。这里计入合数范数和素性未判定的行。

| $k$ | 可检验行 | $Y=2$ | $Y=4$ | $Y=8$ |
|---:|---:|---:|---:|---:|
| 4 | 3 | 0 | 0 | 0 |
| 5 | 10 | 4 | 3 | 0 |
| 6 | 23 | 5 | 1 | 0 |
| 7 | 91 | 24 | 8 | 5 |
| 8 | 258 | 87 | 25 | 9 |

命令为 `python3 unit_window_ancestor.py 4 5 6 7 8`，需要 NumPy、gmpy2。对 $M=\lfloor\sqrt{v/N}\rfloor$，检查 $a=1,\ldots,M$ 即可取到绝对最小值（另行考虑 $a=0$）。事实上，圆周上 $M+1$ 个剩余类 $a p^{-1}\bmod v$ 中有相邻一对圆距至多 $v/(M+1)$，其差给出目标值 $\le\sqrt{vN}$；更大 $|a|$ 的第一分量已经超过此界。每个 $a$ 取 $-p^{-1}a$ 的居中剩余。判断阈值用整数平方比较。有限结果没有断言所有尺度上的分子分布。[复算脚本](unit_window_ancestor.py)

[Lean 模块](Formal/DecimalBlocks/UnitWindowLattice.lean)检验了相对单位基变换、较浅条件的消去、互素部分约去、取最大局部素数幂、祖先格的整基及其逆变换、实行列式的范数界、十进制滞后余因子的指数损失、(2) 中的缩放同余、(3) 中的行列式整除和 (4) 中的精确素理想筛条件。逐次极小的装配、(1) 的全局局部乘积及 (3) 的数对计数使用书面证明。
