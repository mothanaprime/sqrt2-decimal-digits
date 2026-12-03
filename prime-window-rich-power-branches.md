# 任意真实割线上的可约幂与素数行

设 \(N=10^k,\ H=\lfloor\sqrt N\rfloor,\ r=\lfloor N^{1/10}\rfloor\)。固定候选素步长 \(H/(2r)<q\le H/r\) 及右端 \(0\le E<N\)。取 \(1\le t<r,\ d=qt,\ a=E-d\ge0,\ Q=10^E-10^a\)。点集由不同的真实既约行 \((Q,p)\) 构成，满足 \(|p-\sqrt2Q|<1/N,\ (p,Q)=1\)。可选取其中任何子集。把直线上的 \(|p^2-2Q^2|\) 为素数的点称为素数行。

**定理。** 对充分大的 \(k\) 和 \(E\ge3H\)，每条含至少两个所选点的实直线，其全部可约幂分支合计只有绝对有界个素数行。容许每条行分别选取任意大的幂次。不同组、端点和直线共用同一个上界。下文的可约性是以物理起点差为指数的有理多项式可约性，与[短周期临界线的定义](prime-window-power-factors.md)相同。这里允许整段滞后、任意直线截距和任意模板分母。证明最后另给一个无需预选直线的组平均上界。

## 用实际窄带估计直线的根

不同点的 \(Q\) 不同，故直线可写为 \(p=\beta Q+R\)，其中 \(\beta,R\in\mathbb Q\)。若 \(R=0\)，两点给出同一既约分数 \(p/Q\)，与其分母不同矛盾。两行的横坐标差至少 \(9\cdot10^{E-H}\)。从两个实际误差相减得到
\[
 |\beta-\sqrt2|\le \frac{2}{N|Q_1-Q_2|},\qquad
 0<|R|\le \frac{1}{N}+|\beta-\sqrt2|10^E
 \ll \frac{10^H}{N}.                                                    \tag{1}
\]
记该线上最小起点 \(a_0\)，并取
\[
 g=\gcd_{a>a_0}(a-a_0),\quad X=10^g,\quad n=(a-a_0)/g,\quad
 T=10^{a_0},\quad d_0=E-a_0,\quad S=10^E .
\]
在线上写 \(Q=T(10^{d_0}-x)\)，真实点满足 \(x=X^n\)。在 \(\mathbb Q[x]\) 中定义范数多项式
\[
 P(x)=\big(\beta T(10^{d_0}-x)+R\big)^2-2T^2(10^{d_0}-x)^2 .
\]
首项系数非零，因为 \(\beta\) 有理。在 \(K=\mathbb Q(\sqrt2)\) 中选择使 \(p+\sqrt2 Q=0\) 的根
\[
 \gamma=10^{d_0}+\frac{R}{T(\beta+\sqrt2)} .
\]
因 \(R\ne0\)，根与其共轭不同，\(P\) 在 \(\mathbb Q\) 上不可约。对真实指数 \(n\)，有
\[
 \frac{\gamma X^{-n}}{10^d}-1=\frac{R}{S(\beta+\sqrt2)},\qquad d=E-a.
                                                                         \tag{2}
\]
由 (1) 右边非零，且绝对值 \(\ll 10^{H-E}/N\)。特别地 \(\gamma X^{-n}>1\)，这里 \(d\ge1\)。

对每个 \(h\ge2\)，令 \(u=(a-a_0)\bmod h\)。一行在 \(h\) 次分支可约，指 \(P(10^u Z^h)\) 可分解为两个正次数有理多项式。按起点平移基点 \(a_0\) 时，根和底数同时乘以对应的十进制幂，适配于该行的可约性保持。

## 可约性迫使一个绝对有界的素指数

取 \(\xi^h=\gamma10^{-u}\)。由 \(K=\mathbb Q(\gamma)\subseteq\mathbb Q(\xi)\) 的塔式次数公式，\(P(10^u Z^h)\) 可约等价于 \(Z^h-\gamma10^{-u}\) 在 \(K\) 上可约。Vahlen–Capelli 判据的四次幂例外要求 \(\gamma10^{-u}=-4b^4\)。这在所取的正实嵌入上不可能。因此某个素数 \(j\mid h\) 满足 \(\gamma10^{-u}\in K^j\)。又 \(gn\equiv u\bmod h\)，可写
\[
                  w^j=\gamma X^{-n},\qquad w\in K,\quad w>1.             \tag{3}
\]
反过来，若 (3) 对某 \(j\) 成立，该行的 \(j\) 次分支即已可约。\(w\) 非有理，因为其 \(j\) 次幂非有理。\(w\) 和 10 乘法独立。事实上 5 在 \(K\) 惰性，取其赋值 \(v_5(10)=1\)。若 \(w^b=10^c,\ b\ne0\)，则 \(c/b=v_5(w)\in\mathbb Z\)，正实嵌入给出 \(w=10^{c/b}\)，矛盾。[Rowlinson 对 Capelli 定理的证明](https://doi.org/10.4153/CMB-1964-042-9) · [Schinzel，二项式定理 A](https://bibliotekanauki.pl/articles/1359644.pdf)

用绝对对数 Weil 高度 \(\mathrm h\) 及自然对数。由于 \(|p|\le2S\)，两整点求斜率给 \(\mathrm h(\beta)\le E\log10+\log4\)，再代入 \(R=p-\beta Q\) 得 \(\mathrm h(R)\le3E\log10+\log16\)。根的公式与 \(a_0+d_0=E,\ gn\le H\le E\) 给
\[
   \mathrm h(\gamma X^{-n})\le 6E\log10+O(1)\le15E,\qquad
   \mathrm h(w)\le15E/j .                                                \tag{4}
\]
非有理实二次数 \(w>1\) 满足 \(\mathrm h(w)>1/22\)。若其 Mahler 测度小于 \(1.1\)，最小多项式必首一，且非零常数项只能为 \(\pm1\)。此时 \(1<w<1.1\) 的代数迹为 \(w+1/w\) 或 \(w-1/w\)，分别落在 \((2,3)\) 或 \((0,1)\)，都违反迹的整性。故 \(\mathrm h(w)\ge\frac12\log(1.1)>1/22\)，从而 \(j\le330E\)。

置 \(\Lambda=j\log w-d\log10\)。由 (2) 和 \(E\ge3H\)，充分大 \(k\) 时 \(0<|\Lambda|\le e^{-E}\)。常用 Matveev 界在 (4) 下先给 \(j\ll\log N\)。要使上界对尺度一致，使用 Laurent 两对数定理中的加权参数。取其推论 2 的 \(D=2,\ m=10,\ C_2=25.2\)，并置
\[
 \alpha_1=10,\quad\alpha_2=w,\quad b_1=d,\quad b_2=j,\quad
 \log A_1=\log10,\quad\log A_2=200E/j .
\]
这些值满足 \(\log A_i\ge\max(\mathrm h(\alpha_i),D^{-1}\log\alpha_i,D^{-1})\)，而
\[
  b'=\frac{d}{2\log A_2}+\frac{j}{2\log A_1}< j .
\]
Laurent 的下界因而给出
\[
  -E\ge\log|\Lambda|
   \ge-200000\,\frac Ej\,\max\{\log j+1,5\}^2 .
\]
于是 \(j\le200000\max\{\log j+1,5\}^2\)，特别是 \(j<10^8\)。最后一步用 \(x/(1+\log x)^2\) 在 \(x>e\) 递增，在 \(10^8\) 已大于 \(200000\)。这个数值只作统一上界，实际判定某个分支可直接分解相应多项式。[Laurent，刊页 327–328，推论 2 与表 1](https://www.impan.pl/shop/en/publication/transaction/download/product/82485#page=4) · [Matveev 原文](https://www.mathnet.ru/eng/im314)

## 在整坐标上数素数值

令 \(Y_n=(X^n-1)/(X-1)\)，写 \(Q_0=S-T\)。直线上有
\[
         Q=Q_0-T(X-1)Y_n,\qquad p=p_0+cY_n,\qquad c=-\beta T(X-1).
\]
\(c\) 是整数。每个 \(cY_n=p-p_0\) 都是整数，而线上所有正 \(n\) 的最大公因数是 1。由 \(\gcd(X^i-1,X^j-1)=X^{\gcd(i,j)}-1\)，相应 \(Y_n\) 的最大公因数也是 1。因此
\[
  F(Y)=(p_0+cY)^2-2(Q_0-T(X-1)Y)^2\in\mathbb Z[Y]
\]
在实际整数 \(Y_n\) 上恰等于有号范数，且 \(F(Y)=P(1+(X-1)Y)\)。

对 \(j<10^8\) 和 \(0\le v<j\)，写 \(n=v+jm\)。多项式
\[
  F_{v,j}(Z)=F\!\left(Y_v+X^v Z\sum_{i=0}^{j-1}(1+(X-1)Z)^i\right)
    \in\mathbb Z[Z]
\]
满足 \(F_{v,j}(Y_m)=F(Y_n)\)，并等于 \(P(X^v(1+(X-1)Z)^j)\)。它和物理指数分支 \(P(10^{(gn\bmod j)}Z^j)\) 的自变量只差可逆有理仿射代换，因为 \(X^v/10^{(gn\bmod j)}\) 是有理数的 \(j\) 次幂。因此若 (3) 由 \(j\) 见证，\(F_{v,j}\) 在有理数上可约。Gauss 引理给出 \(F_{v,j}=AB\)，其中 \(A,B\) 为正次数整系数多项式，可把原多项式的整系数公因子并入其中一个因子。

若 \(|F_{v,j}(Y_m)|\) 为素数，则 \(A(Y_m)\) 或 \(B(Y_m)\) 等于 \(1\) 或 \(-1\)。四个方程一共至多 \(2\deg A+2\deg B=4j\) 个整数解；不同 \(m\) 有不同的 \(Y_m\)。故整条线上被至少一个 \(h\ge2\) 见证的素数行至多
\[
                    4\sum_{\substack{j<10^8\\ j\ \mathrm{prime}}} j^2 .
\]
这给出定理中的绝对常数。它与共同角中心、周期分母和端点处的点数均无关。

## 每个点都可自选富线

在某个 \((q,E)\) 上设共有 \(m\le r-1\) 个所选点。取整数 \(B\ge2\)。Szemerédi–Trotter 关联定理给出含至少 \(B\) 点的直线数为 \(O(m^2/B^3+m/B)\)。对每条线应用前面的绝对上界，以下数量即为 \(O(m^2/B^3+m/B)\)：能选到一条至少含 \(B\) 个所选点的直线、且在该线上至少一个适配幂分支可约的素数行数。每个点可以使用自己的直线和幂次。相交直线对同一点的重复计数只会提高上界。[Szemerédi 与 Trotter 原论文](https://trotter.math.gatech.edu/papers/38.pdf)

沿所有端点求和。\(E<3H\) 时每个标签至多有 \(3H\) 行。其余端点逐点集应用上式，再除以 \(r-1\)。因此对每个候选 \(q\)，得到这类真实素数行的组平均
\[
                   O\!\left(H+N\big(r/B^3+1/B\big)\right).               \tag{5}
\]
取 \(B=\lceil r^{1/3+\varepsilon}\rceil\)，\(0<\varepsilon<2/3\)。除去早段项后，(5) 为 \(O(Nr^{-3\varepsilon}+Nr^{-1/3-\varepsilon})\)，是固定幂节省。余下素数行可能没有经过富线，也可能经过富线且其适配幂多项式个个不可约。尚未得到这两部分的总量上界。

[Lean 模块](Formal/DecimalBlocks/PrimeWindowRichPowerBranches.lean)检验了由两个窄带误差得到割线斜率界、几何和的整坐标代换，以及任一非常数整多项式取两种单位值的次数上界。Laurent、Vahlen–Capelli 及 Szemerédi–Trotter 定理在书面证明中使用。
