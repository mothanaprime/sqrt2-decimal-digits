# 小素数筛能否排除平方分母构造

令 $N=10^k,\ H=\lfloor\sqrt N\rfloor,\ r=\lfloor N^{1/10}\rfloor$，候选素数满足 $H/(2r)<q\le H/r$，记 $F_0(P,Q)=P^2-2Q^2$。称一行过深度 $Z$ 的筛，如果其值没有任何 $p\le Z$ 的素因子。以下所有标签和分母仍为实际的 $d=qt,\ 1\le t<r,\ Q=10^i(10^d-1)$，并要求完全既约、孤立及实内点条件。

**结论。** 对充分大的 $k$，取 $Z\ge10$、$D=\log(3Z)\le\sqrt N/k^2$。可在时间段 $[N/3,2N/3]$ 中安排数字，使每个候选 $q$ 的过筛行的组平均同时至少为
\[
                 c\,\frac{N}{k^3\log(2k)D}.                              \tag{1}
\]
不同 $k$ 的这些时间段及所需保护位可以取为不交，所以可以对每个充分大尺度同时选定同一个实数的数字，使用的是固定检验型 $F_0$。特别地，任意固定 $\beta>0$ 都可取 $Z=N^\beta$，甚至可取 $Z=\exp(\exp(\sqrt{\log N}))$，仍有 $N^{1-o(1)}$ 的组平均。这个实数的根未被要求属于 $F_0$。对任意**有限**多个尺度，后文再给一个判别式为 8 的二次无理数，使行通过其自身本原二次型的同样筛选。[平方分母的主构造](prime-window-square-shadow.md)

## 每个复制块中与自由前缀无关的既约行

取最大的 $s$ 使 $s(10^s-1)\le NH/8$，用 $s,s-1$ 两类块。每类记实际参数为 $w$，$B=10^w-1$，均有 $wB\asymp NH$ 且 $w\asymp k$。两数 $10^s-1,10^{s-1}-1$ 的最大公因子为 9，因此每个候选至少可用一类，按 $q\nmid B$ 选。设前缀截止时间 $I$，$A=\lfloor10^I x\rfloor$，随后复制 $1/B^2$ 的前 $W$ 位小数。对任意后续数位都有 $10^I x=A+1/B^2+\delta$，$|\delta|\le10^{-W}$。

取素数 $h\in[B/(4Nq),B/(3Nq)]$，$j=qh,\ t=wh,\ i=I+wn$。这个固定比值区间有 $\gg r/k^2$ 个素数，且 $t<r$。舍去 $h\mid 10B$ 及 $q\mid 10^{wh}-1$ 的情形：前者至多 $O(k)$ 个，后者因 $q\nmid B$ 要求 $\operatorname{ord}_q(10)/\gcd(\operatorname{ord}_q(10),w)>1$ 整除素数 $h$，至多剔除一个。写
\[
 X=10^{wn}(10^{wj}-1),\quad Q=10^I X,\quad B^2 C=X-jB,
 \qquad P=AX+C .                                                        \tag{2}
\]
由二项式展开，$C$ 是整数，且 $2C\equiv j(2n+j-1)\pmod B$。选 $1\le n\le W/(2w)$，$\gcd(2n+j-1,B)=1$。这些 $n$ 在该区间至少有 $\gg W/(k\log(2k))$ 个。事实上 $B$ 为奇数，每个平方自由 $m\mid B$ 排除一个 $n\bmod m$，容斥给主项 $\lfloor W/(2w)\rfloor\varphi(B)/B$ 与误差 $O(2^{\omega(B)})$。由 $\log B=O(k)$ 及 $\omega(B)!\le B$，误差为 $N^{o(1)}$。在 $p=\log B$ 截开欧拉乘积可得 $\varphi(B)/B\gg1/\log(2k)$。

有 $\gcd(j,X)=1$。在 $p=q$ 处，这是上述 $q\nmid10^{wh}-1$ 及费马定理。在 $p=h$ 处，$\operatorname{ord}_h(10)\mid wqh$ 将给 $\operatorname{ord}_h(10)\mid w$，因为 $q>h$ 且该阶整除 $h-1$，与 $h\nmid B$ 矛盾。因此 $\gcd(C,X)=1$，由 (2) 在 $p\mid B$ 处的二次剩余式和在 $p\mid X,\ p\nmid B$ 处的 $B C\equiv-j\pmod p$ 分别得出。因 $10\mid X$，对任何 $A$ 均有 $\gcd(P,Q)=1$。又
\[
          xQ-P=j/B+\delta X .                                          \tag{3}
\]
$1/(4N)\le j/B\le1/(3N)$。只要 $W\ge 4H+O(k)$，误差 $|\delta|X\le10^{-W/2+H}$，故每行都是严格内点，十倍误差使后一位退出，且 $(P,10)=1$ 使前一位退出。这些用于计数的行的下标、余数公式及完整既约性都与 $A$ 的自由选择无关。

## 一个前缀对整张行表的筛选

在每个复制块之前留 $K$ 位独立、均匀的自由数字。条件于所有过去，$A$ 均匀取遍 $10^K$ 个连续整数。对固定一条 (2)，如果 $p\mid X$，则由 $(C,X)=1$ 可知 $F_0(P,Q)$ 模 $p$ 总为非零平方，包含 $p=2,3,5$。若 $p\nmid X$，则 $p\nmid Q$，且模 $p$ 的坏事件为
\[
              (AX+C)^2=2(10^I X)^2 .                                     \tag{4}
\]
惯性素数没有坏类。在分裂素数 $p\equiv1,7\pmod8$ 恰有两个坏类 $A\equiv\pm10^I\sqrt2-C/X$。独立均匀剩余类模型的存活概率于是至少为
\[
     \prod_{\substack{p\le Z\\p\equiv1,7\ (8)}}(1-2/p)
                      \gg \frac1{\log(3Z)} .                            \tag{5}
\]
每一分裂因子的对数与 $2\log(1-1/p)$ 相差 $O(1/p^2)$，再用模 8 的 Mertens 乘积即可。[Williams，等差数列的 Mertens 定理](https://doi.org/10.1016/0022-314X(74)90032-8)

若 $Z=N^\beta,\ 0<\beta<1$，可直接令每块的 $A\bmod\prod_{p\le Z}p$ 独立均匀。给定过去，用长 $O(Z)$ 的自由数字即可在连续整数中为每个类选一个代表，因 Chebyshev 界给素数积的对数为 $O(Z)$。对以下更深的筛，使用较短的连续自由串。取奇数 $J\asymp C\log(2D)$，$K=\lceil C'JD\rceil$，其中 $C,C'$ 为充分大的绝对常数。对 $j\le J$ 个不同素数坏事件的交，CRT 给至多 $2^j$ 个类，其在真实自由串上的概率与独立模型相差至多 $2^j10^{-K}$。奇阶 Bonferroni 为存活率的下界。在独立模型，截断损失至多
\[
       \frac{(\sum_{p\le Z}2/p)^{J+1}}{(J+1)!}\ll D^{-3};
\]
$\sum1/p\ll\log(2D)$，并取 $C$ 足够大。所有离散误差合计 $\ll (J+1)(2Z)^J10^{-K}\ll D^{-3}$。增大常数处理小的 $Z$，故任意过去及任意真实行的条件存活率至少 $c_0/D$。[项目中用奇阶 Bonferroni 处理短自由串的旧证明](private-prime-rough.md)

取每种 $w$ 各 $m=\lceil C_1 kD\rceil$ 个复制块，$W\asymp N/(kD)$ 使之全落在指定时间段。由 $D\le\sqrt N/k^2$ 有 $W/H\to\infty$、$K=o(W)$。对固定 $q$，只用其一种可用类型。横跨该类型的全部块，每块在上述位置截取同样多的 $M\gg (r/k^2)W/(k\log(2k))$ 条确定边；例如按固定顺序取 $M$ 条。令 $Y_b\in[0,1]$ 为第 $b$ 块过筛的比例。行间可有任意依赖。条件均值满足 $\mathbb E(Y_b\mid\mathrm{past})\ge c_0/D$。凸性给 $e^{-y}\le1-(1-e^{-1})y$ 于 $[0,1]$。逐步条件化再用 Markov 得
\[
  \Pr\!\left(\sum_{b=1}^mY_b\le \frac{c_0m}{2D}\right)
       \le \exp[-(1/2-e^{-1})c_0m/D] .                                  \tag{6}
\]
取 $C_1$ 足够大，在至多 $N$ 个候选上求并仍小于一。某组自由数字于是对所有 $q$ 同时给出 $\gg mM/D$ 条过筛行，除以 $r-1$ 即 (1)。严格的 (3) 命中对这些前缀的每个延拓都成立，可以逐尺度继续。

## 有限观测落在一个判别式 8 的实际根上，及系数高度

固定任意有限个充分大尺度，记最大尺度为 $N_*$，最大筛界为 $Z_*$。把尚未使用的开头数字固定在 $[1.7,1.8]$ 内，再取上述共用数字并补足成深度 $N_*$ 的整个前缀圆柱。所有保护位已计在各自块内。取圆柱中点 $u/v$，可取 $v=10^{N_*+1}$，$u$ 为相应的整数，不必既约。令 $M=\prod_{p\le Z_*}p$，$\alpha=\sqrt2$，选择 $T=M$ 或 $-M$ 使 $Tv(v\alpha-u)>0$，并定义
\[
 g=I+T\begin{pmatrix}uv&-u^2\\v^2&-uv\end{pmatrix} .                  \tag{7}
\]
该整数矩阵的行列式是 1，且 $g\equiv I\pmod M$。直接计算得
\[
 g\cdot\alpha-\frac uv=\frac{v\alpha-u}{v(1+Tv(v\alpha-u))},
 \qquad |g\cdot\alpha-u/v|<\frac1{Mv^2} .                               \tag{8}
\]
故 $x'=g\cdot\sqrt2$ 位于同一圆柱，实际最近整数、分母和孤立内点条件均保留。取
\[
                F(P,Q)=F_0\bigl(g^{-1}(P,Q)^{\mathsf T}\bigr).
\]
这是 $x'$ 自己的本原整系数齐次二次型，判别式 8。由于 $F\equiv F_0\pmod M$，每条在相应尺度通过筛的原行，其真实非零范数 $F(P,Q)$ 都对该尺度的所有 $p\le Z$ 互素。二次系数高度 $H(F)$ 定为其三个系数绝对值的最大值。因 $|u|\le 2v$，(7) 的元素绝对值 $\ll Mv^2$，遂有
\[
       H(F)\ll M^2v^4,\qquad
       \log H(F)\ll N_*+Z_*,\qquad
       \log(2+|F(P,Q)|)\ll N_*+Z_* .                                   \tag{9}
\]
最后一式用 $|P|,Q\ll 10^{N_*}$。还有不指定任何额外素数的下界。写 $F(P,Q)=aP^2+bPQ+cQ^2$，因 $u/v\in[1.7,1.8]$ 与两个实根均相隔正数，
\[
 a=(1-Tuv)^2-2(Tv^2)^2\asymp M^2v^4>0 .
\]
对 $\epsilon=P-Qx'$ 有 $F(P,Q)=a\epsilon^2+(2ax'+b)Q\epsilon$，其中 $|2ax'+b|=\sqrt8$。严格内点给 $c_1/N\le|\epsilon|<1/N$。又 $a\gg N_*10^{N_*}$，所以第一项压过第二项，各过筛行的真实范数都满足
\[
                 F(P,Q)\gg M^2v^4/N_*^2>Z_* .
\]
最后一步可用 Chebyshev 对 $\log M$ 的下界，亦可用 Bertrand 定理 $M\ge Z_*/2$ 及 $v=10^{N_*+1}$。故每个这样的真实范数确有大于其本尺度筛界的素因子。若各尺度 $Z=N^\beta,\ 0<\beta\le1$，变换后的系数与所有这些实际范数都只需 $O(N_*)$ 位数字。高度界是 (7) 的直接上界，未要求各尺度共用一个与观测无关的部分商上界。

还可给每个不同既约分数指定有限多个大于 $Z_*$ 的互异私有素数 $\lambda\equiv1\pmod8$，各满足 $v_\lambda(F(P,Q))=1$ 且不整除其余各行的范数。须按[已有有限局部条件](local-norm-discriminant.md)避开所有分母以及两行斜率差与相应平方差的有限坏素数。这里各尺度使用不同物理起点区间，分母由 $i,d$ 唯一决定。令 $L=M\prod\lambda^2$。取 $0\le u_0<L$，要求 $u_0=0\bmod M$，且在各 $\lambda^2$ 上给出指定平移。将 (7) 的输入换成 $\alpha=u_0+\sqrt2$、$T=\pm L$，再把所构造的矩阵右乘 $\left(\begin{smallmatrix}1&u_0\\0&1\end{smallmatrix}\right)$。所得 $g$ 依然给正确的小数前缀，在 $L$ 上约化为指定平移，且各元素 $\ll L^2v^2$。有私有素数要求时相应的高度界为
\[
       \log H(F),\quad \log(2+|F(P,Q)|)
                  \ll N_*+Z_*+\sum_{\lambda}\log\lambda .              \tag{10}
\]
每行若获一个这样的大素因子，就有 $|F(P,Q)|>Z_*$。粗糙性和这些局部估值均未证明范数为素数。判别式 8 的根可以随整份有限观测改变，$x'=\sqrt2$ 也没有在构造中固定。[筛同余与抛物矩阵的 Lean 核验](Formal/DecimalBlocks/PrimeWindowRoughShadow.lean)

## 较深筛界的另一个有限高度上界

记全部选中行的不重复总数为 $R$，$D_*=\log(3Z_*)$。不另指定私有素数时，可将 (9) 改进为
\[
    \log H(F),\quad \log(2+|F(P,Q)|)
       \ll N_*+\min\{Z_*,\ R D_*\log(2D_*)\}.                          \tag{11}
\]
$R\ll N_*^{3/2}$，因为每个尺度至多 $O(NH)$ 种起点、滞后对，尺度按至少 10 倍递增。故 $D_*=N_*^{o(1)}$ 时，系数和范数至多用 $N_*^{3/2+o(1)}$ 位。此项保持全部已选行及各自原来的筛深。

只须证 $Z_*>4R$ 的情形。固定同一中点，在 (7) 中用 $T=\pm M_0 t$，$M_0=\prod_{p\le4R}p$，正整数 $t$ 待选，符号固定以保证 (8)。模 $p\le4R$ 的筛条件自动保留。对 $4R<p\le Z_*$，只取自身筛深 $Z_e\ge p$ 的行 $e$。其变换后二次型值关于 $t$ 是次数至多二的多项式：$g^{-1}$ 的各项关于 $t$ 都至多一次。在 $t=0$ 处是 $F_0(P_e,Q_e)\not\equiv0\pmod p$；这个非零性只用于刚才选定的行。合并该素数上的所有约束，至多禁止 $b_p\le2R<p/2$ 个 $t$ 剩余类。在独立模型中，$\mu=\sum b_p/p\le C R\log(2D_*)$，存活率至少 $\exp(-2\mu)\ge\exp[-2C R\log(2D_*)]$。

取奇数 $J$ 在 $C'R\log(2D_*)$ 的固定倍数内。令 $C'$ 足够大，使 $(e\mu/(J+1))^{J+1}\le\tfrac14\exp[-2C R\log(2D_*)]$；偶数层的独立模型尾项不超过此值。取 $t$ 均匀于 $1,\ldots,10^K$。所有直到 $J$ 层的 CRT 计数误差至多 $(J+1)(2RZ_*)^J10^{-K}$。取 $K=\lceil C'' J D_*\rceil$，因 $R<Z_*$，可使这项也至多为上述存活率下界的四分之一。奇阶 Bonferroni 故给正的真实存活率。在找到的 $t$ 处，$\log|T|\ll R+K\ll RD_*\log(2D_*)$，代回 (7)–(9) 的高度计算得 (11)。正下界仍给 $F(P,Q)\gg v^4/N_*^2>Z_*$，因为这里 $\log Z_*\le\sqrt{N_*}$。
