# 真实 Pell 范数及其因子的十进制数位精度

取原表的 $N=10^k$, $d=qt\le H=\lfloor\sqrt N\rfloor$, $Q=10^i(10^d-1)$, $i+d<N$。令 $|P-\sqrt2 Q|<1/N$，$D=|P^2-2Q^2|$。设 $D=c\ell$，$c,\ell$ 为正整数。所有对数以十为底。以下界同时适用于实际素数范数（$c=1$）、大素因子以及合数因子。

**结论。** 在自然密度一的尺度 $k$ 上，对每个候选 $q$、每条这样的行以及每个 $0<L\le j\le 1+\lfloor\log\ell\rfloor$（$j$ 为整数），有
$$
 \left|\frac{\ell}{10^j}-\frac ab\right|\le10^{-L},\quad a\in\mathbb Z,\quad b\in\mathbb Z_{>0}
 \quad\Longrightarrow\quad L\le3\log b+\log c+O_\epsilon(A_k).
 \tag{1}
$$
用已发表的 Evertse–Ferretti 定理可取 $A_k=N k^{-1/4}(\log(2k))^{1/2+\epsilon}$。改用 Stephan 的多权区间定理可取 $A_k=N k^{-1/2}(\log(2k))^{1+\epsilon}$。两个结论各有自己的密度一尺度集。固定任意小常数 $y>0$ 后一次选定下文网格，越过全部有限高度区间，再令 $y$ 趋零，还给出沿全部尺度的无速率误差 $o(N)$。尤其在范数本身为素数时，它任意位置的长 $L$、周期 $s$ 的数字段都满足 $L\le3s+O_\epsilon(A_k)$。因为前缀整数后接循环节给 $\ell/10^j$ 的一个近似，分母至多 $10^s-1$。若 $i+d\asymp N$ 且命中在内点，素数有 $\asymp N$ 位，故其十进串中至少有 $\gg N/A_k$ 段极大常数字段。由此对长常数字段得到定量排除，它仍允许大量数字复杂的素数。[以往的定性五维方法](private-prime-digits.md) · [Evertse–Ferretti 定理 2.3](https://annals.math.princeton.edu/2013/177-2/p04) · [Stephan 预印本定理 2.1](https://arxiv.org/abs/2611.16536)

**压到三个有理坐标。** 先证 $c=1$。写 $B=10^i,U=10^d-1,e=P-\sqrt2BU,\sigma=\operatorname{sgn}(P^2-2Q^2)$。取
$$X=bPU,\qquad Y=bBU^2,\qquad Z=\sigma a10^{j-i}.$$
二次性给出精确恒等式
$$
 2\sqrt2 B\left(X-\sqrt2 Y-\frac{Z}{2\sqrt2}\right)
  = \sigma(bD-a10^j)-be^2.                                               \tag{2}
$$
由于 $L\le j$，右边的绝对值 $\ll b10^{j-L}$。有 $D\ll Q/N$，且由 $10^{j-1}\le D$ 得 $|a|10^j\ll bD$。由此 $|Z|\ll b10^d$。考虑固定数域 $\mathbb Q(\sqrt2)$，在每个无穷位用选定共轭的三个形式 $X-\sqrt2Y-Z/(2\sqrt2),Y,Z$，在有限位用坐标。先用下表的名义对数指数，对每个无穷位允许 $2d+O(1)$ 的额外误差。表中 $w_p=\log p$，局部次数权另行相乘，$g=\log b$。

| 位 | 第一形式 | 第二形式 | 第三形式 |
|---|---:|---:|---:|
| 无穷位 | $g+j-L-i$ | $g+i$ | $g$ |
| $p=2,5$ | $0$ | $-iw_p$ | $(i-j)w_p$ |

其余位坐标的对数均不大于零。名义指数的各地均值相加为 $g-L/3$。因此扭曲高度的对数至多 $g-L/3+2d+O(1)$。具体取 $W=i+j+L$，$T=10^{12W}$，局部权为名义指数减去该行均值，再除以 $12W$ 并乘相对局部次数。每行极差至多 $2W$，全部活动位的正上界之和至多 $3\cdot2/12$。若改用整数坐标清除 $Z$ 的分母，乘积公式保持扭曲高度。

**例外空间全部排除。** 在 $K\le k<2K$ 中取 $1/K\le y\le1$，令 $A=yN$。考虑 $L>3g+A$ 的见证。因 $d\le\sqrt N=o(A)$，其高度对数 $\le-A/4$（$K$ 足够大）。$W\ge A$，又 $i\le N$, $j\le N+O(1)$，故 $W\le4N$。归一化向量 $(X/Y,1,Z/Y)$ 一致趋向 $(\sqrt2,1,0)$，因为 $X/Y=P/Q$，$|Z/Y|\ll 1/Q$，且 $Q\ge10^q-1\to\infty$。例外子空间属于固定有限清单，取其有理点张成的真有理子空间。同前，任何可能反复包含见证的有理关系必在极限点成立。由于 $\sqrt2$ 无理，这样的非平凡关系只有 $Z=0$。但 $D/10^j\ge1/10$ 且 $L>A\to\infty$，所以 $a$ 严格为正。

下余尺度计数可逐项核算。指数 $\delta=y/200$ 满足 $H_{\mathcal L,\mathbf c,T}\le T^{-\delta}$。常数还留有余量在固定权网格中将高度对数增加至多 $A/100$。权只依赖 $i/W,j/W$，因为 $L/W=1-i/W-j/W$ 且实位的 $g$ 在中心化中消去。故固定权版本需 $O(y^{-2})$ 个网格代表，多权版本只需一族。每次定理提供 $O(y^{-2}\log(2/y))$ 个区间、幂宽 $O(1/y)$，初始对数高度门槛 $O(1+1/y)$ 已由 $W\ge y10^K$ 越过。因 $y10^k\le W\le4\cdot10^k$，每个区间中至多 $O(\log(2/y))$ 个整数尺度。两个版本的坏尺度数分别为 $O(y^{-4}\log^2(2/y))$ 和 $O(y^{-2}\log^2(2/y))$，代入相应的 $y$ 便是 $o(K)$。一般因子将 $a$ 换为 $ca$ 就给 $D/10^j$ 精度 $L-\log c$ 的见证；若此精度非正，结论已成立。由此得到 (1)。[计数所用的区间定理细节](prime-window-additive-precision.md) · [二次恒等式与局部权的 Lean 检验](Formal/DecimalBlocks/PrimeWindowNormDigitPrecision.lean)
