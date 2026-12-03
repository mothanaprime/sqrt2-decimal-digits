# 固定起点时块后，大周期行在时间和标签上同时稀疏

令 \(N=10^k,\ H=\lfloor\sqrt N\rfloor,\ r=\lfloor N^{1/10}\rfloor\)，素数 \(H/(2r)<q\le H/r\)，写 \(U_n=10^n-1\)，十进对数记为 \(\log_{10}\)。原行仍由 \(E=i+qt<N,\ 1\le t<r,\ Q=10^i U_{qt}\)、距离 \(\sqrt2Q\) 小于 \(1/N\) 的最近整数 \(P\) 和 \(\gcd(P,Q)=1\) 给出，可继续施加孤立及素数范数筛选。

**真实行的逐组上界。** 取 \(B\le C_0 N^{1/25}\)，\(Y\ge N^{7/5}\)。每条原行可自行寻找一个既约有理数 \(a/b\)，满足
\[
 \gcd(b,10)=1,\quad b\le10^{q/3},\quad
 |10^i\sqrt2-a/b|\le10^{-qt},\quad p=\operatorname{ord}_b(10)\ge Y.
\]
要求其真实截距 \(P-U_{qt}a/b\) 的既约分母 \(b_c=b/\gcd(b,U_{qt})\) 的十进周期 \(h=\operatorname{ord}_{b_c}(10)\le B\)，约定模 1 的阶为 1。对**每一个**候选素数 \(q\)，这些行的组内平均至多为
\[
                       O_{C_0}\left(\frac{N}{k\log_{10}Y}\right).           \tag{1}
\]
有理数可逐行选择，无须指定任何素数陪集，也无须 \(b\) 整除某个 \(U_s^2\)。特别地，\(p\ge N^{7/5}\) 给 \(O(N/k^2)\)；\(\log_{10}p\ge N^{1/40}\) 给 \(O(N^{39/40}/k)\)。这是[前序逐标签大分母分支](prime-window-lagwise-templates.md)中实际父行的必要条件，因此 (1) 也控制该分支对应的原行。若 \(h\le B\) 且此类行存在，自下文 (2) 亦有 \(\log_{10}p\le B+O(k)\)。

### 同一时块的可用标签

将源时刻分成长 \(w=\lfloor q/4\rfloor\) 的区间。若区间内两份相位在时刻 \(i\le i'\) 给出 \(a/b,a'/b'\)，则 \(|10^{i'-i}a/b-a'/b'|\le2\cdot10^{w-q}<10^{-2q/3}\)。不同有理数的间距至少为 \(1/(bb')\ge10^{-2q/3}\)，故 \(10^{-i}a/b=10^{-i'}a'/b'=z\)。乘十保持既约分母，这个时块的全部合格行共用一个 \(b\) 和一个 \(p\)。

任取块内曾出现过的标签 \(t\)。由截距分母有 \(b\mid U_{qt}U_h\)。[乘法阶的乘积提升](prime-window-ramp-factors.md)给出
\[
             p\mid [qt,h]U_{(qt,h)}
                 =q[t,h]U_{(t,h)},                                   \tag{2}
\]
其中方括号为最小公倍数，圆括号为最大公因数。这里用到 \(q>r,B\)。简证是 \(U_u U_v\mid U_{[u,v]}U_{(u,v)}\)，而 \(U_{(u,v)}\mid U_{[u,v]}\)，故后者整除 \(U_{[u,v]U_{(u,v)}}\)，由二项式展开即得。于是 \(p\mid C_t U_t,\ C_t=q[t,h]\le qrB\le C_0N^{27/50}\)。

任取由块内**可能不同的源位置**给出的两个标签 \(t,t'\)。若 \(p\mid C_t U_t,C_{t'} U_{t'}\)，则 \(p\mid C_t C_{t'}\gcd(U_t,U_{t'})=C_t C_{t'} U_{(t,t')}\)。例如先将两被除数各补乘另一个系数再取最大公因数即可。结合 \(p\ge N^{7/5}\)，得到
\[
     (t,t')\ge\log_{10}p-\tfrac{27}{25}k-O_{C_0}(1)
                \gg \log_{10}p.
\]
同一标签与自身也满足此式。Green–Walker 定理 1.1 表明，若区间 \([X,2X]\) 中整数集 \(T\) 的所有有序对都满足 \(\gcd(t,t')\ge D\)，则 \(|T|\ll X/D\)。这是其一般定理中两集合相同且配对比例为 1 的情形，可固定任一正的定理参数。对 \([1,r)\) 作二进分段并将各段长度作几何求和，整个源块至多有 \(O(r/\log_{10}p)\) 个可用标签。[Green 与 Walker 的原文](https://www.cambridge.org/core/journals/combinatorics-probability-and-computing/article/extremal-problems-for-gcds/D3BE6C493BF68649458DDED6D20AEB55)

固定一个标签，块中的真实起点间距至少为 \(k\)。事实上若 \(0<v<k\)，则 \(|P_{i+v}-10^vP_i|<(1+10^v)/N<1\)，该整数必须为零，与 \(P_{i+v}\) 同 \(10^{i+v}U_{qt}\) 互素矛盾。所以每个标签在该块给出至多 \(1+w/k\) 条原行。共有 \(O(N/w)\) 块，\(w\gg k\)，求和并除以 \(r-1\) 即得 (1)。这一步利用整块标签的并集，分别在每个源点计数无法直接乘上时间因子 \(1/k\)。

### 同时限制大分支上相位分母和周期的高度

在[逐标签清单](prime-window-lagwise-templates.md)的具体参数下，令 \(\mu=N^{-1/50}, J=\lfloor N^{1/50}\rfloor, B\ll N^{1/25}, S\le N^{1/15}\)。每个 \(q,t\) 及长 \(W=\lfloor N^{1/3}\rfloor\) 的源区间可选 \(J\) 个陪集。前序证明在所保留父边上已经给出 \(b\mid U_s^2\)、\(s\le S<q\)，以及在此 \(q,t,W\) 区间内至多 \(O(J)\) 个不同的精确有号截距。同一 \(W\) 区间的源相位也都给相同的全局 \(z\)，可直接用上节相位分离，因为 \(W=o(q),\ \log_{10}b\le2S=o(q)\)。

假设此前的高普通周期分支占原富组总质量 \(\gg P_0rN\mu\)，其中 \(P_0\) 是所选步长数。仍可在此分支保留这么多原始行，并在**每条**上同时实现
\[
   p\gg N^{37/25},\qquad
   \log_{10}p\ll \frac{N^{1/50}}k,\qquad
   (\log_{10}b)(\log_{10}p)\ll N^{1/25}.                            \tag{3}
\]
因而其相位高度满足 \(\log_{10}b\ll N^{1/25}/k\)。前序抽一个共同的 \(s\le S\) 和 \(\gg N^{47/50}/(\log N)^2\) 个真实源位置，以及各自的深返回，均可在这次删行后进行。式 (3) 的前一条高度上界来自 (1)：取 \(\log_{10}Y=C_1/(k\mu)\)，\(C_1\) 足够大时，费用至多主质量的一个小比例。

对乘积高度界，固定一个 \(W\) 块，写 \(y=\log_{10}b,\ g=\log_{10}p\)。在该块将可用标签按其截距周期 \(h\) 分开。对 \(h>y/10\)，同一截距出现的两个时刻 \(i,i'\) 满足 \(h\mid i-i'\)，因为 \(c_{i'}\equiv10^{i'-i}c_i\pmod1\)。每个标签至多贡献 \(O(J(1+W/h))=O(JW/y)\) 条，使用 \(h\le B=o(W)\)。合计至多 \(O(rJW/(yg))\)。

对于 \(h\le y/10\)，有 \(b\mid qU_t U_h\)。证明是写 \(U_{qt}=U_t V\)，其中 \(V=1+10^t+\cdots+10^{(q-1)t}\)。若素数 \(\ell\mid(b,V)\)，因 \(b\mid U_s^2\)，\(10\bmod\ell\) 的阶整除 \(s<q\)；又 \(10^{qt}\equiv1\bmod\ell\)，故 \(10^t\equiv1\bmod\ell\)，进而 \(\ell=q\)。此时写 \(10^t=1+qd\)，二项式展开给 \(V\equiv q\bmod q^2\)，用到 \(q\) 为奇素数。故 \(\gcd(b,V)\mid q\)，由 \(b\mid V U_t U_h\) 即得。两个低 \(h\) 标签由此满足 \(b\mid q^2 U_h U_{h'} U_{(t,t')}\)，所以
\[
 (t,t')\ge y-h-h'-2\log_{10}q\ge 4y/5-4k/5-O(1)\gg y,
\]
因为 \(y\ge g\ge(7/5)k\)。同样的 Green–Walker 估计给至多 \(O(r/y)\) 个标签，每个至多 \(O(W/k)\) 条。块上组平均合计
\[
                  O\!\left(\frac{W}{ky}+\frac{JW}{yg}\right).
\]
在第一轮高度删行后 \(g\ll N^{1/50}/k\ll Jk\)，两项均为 \(O(JW/(yg))\)。只加总 \(yg>C_2 J/\mu\) 的块并取充分大的 \(C_2\)，损失再压至主质量的一小部分。因此得到 (3)。

[有界时间块的标签与行数的 Lean 计数](Formal/DecimalBlocks/PrimeWindowBlockPeriodHeight.lean) · [周期整除与双标签公因子](Formal/DecimalBlocks/PrimeWindowRampFactors.lean)

### 非零斜率的素数筛也能乘入同一个计数

沿用开头的真实行，另要求内点下界 \(1/(10N)\le|P-\sqrt2 Q|\) 及素数范数。令 \(R=H/r,\ S=\lfloor N^{1/15}\rfloor,\ K=\lfloor N^{1/40}\rfloor\)。对每行，要求存在既约相位 \(a/b\)，\((b,10)=1\)，满足
\[
 |10^i\sqrt2-a/b|<\tfrac14 10^{-(qt+5S)},\quad
 b\mid U_j^2\ \text{对某个 }j\le S,\qquad
 h=\operatorname{ord}_{b/\gcd(b,U_{qt})}(10)\le B\le C_0 N^{1/25}.
\]
取 \(s=\operatorname{ord}_{b_{1/2}}10\)，其中 \(b_{1/2}=\prod_{p\mid b}p^{\lceil v_p(b)/2\rceil}\)，令 \(\lambda=b/\gcd(b,U_s)\)。则 \(s\le S,\ b\mid U_s^2,\ \lambda\mid U_s\)，普通周期是 \(s\lambda\)。对任意 \(P_0\ge1\) 个候选步长，所选组内 **\(\lambda>K\)** 的原始素数行组平均，再对这些步长平均，至多
\[
             O_{C_0}\!\left(\frac{N\log k}{k^3}+\frac{N}{P_0}\right).                 \tag{4}
\]
取全体候选，至少半数步长各自满足第一项的量级。也可用[逐标签定理](prime-window-lagwise-templates.md)已抽出的高精度父行，其 \(u\gg S\) 给出所需精度。以下证明同样适用于有一致顶点模板、在下列每个源时块共用分母、满足原行精度 \(|P-zQ|\le2/N\) 的子表。对最后这组较一般的假设，超大分母直接用下文的模 \(s\) 标签上界与真实起点间距即可。

**跨起点统计所有余数类。** 记 \(z=10^{-i}a/b\)。同一物理端点、不同候选给出的模板自动相同，因为各端点相位的误差小于 \(10^{-5S}/4\)，既约分母均不超过 \(10^{2S}\)。将所有起点划分成长 \(w=\lfloor R/8\rfloor\) 的块。块内相位移到较晚的起点后误差至多 \(2\cdot 10^{w-R/2}\)，用同一分数间距可知块内整个源集合共用分母 \(b\)、\(s\) 和 \(\lambda\)。对某个 \(q\)，由块内任意两个真实标签 \(t,t'\)（其起点允许不同）及 (2)，
\[
    \lambda\mid C_t C_{t'} U_{\gcd(s,t,t')},\qquad
    C_t=q[t,h]\ll N^{27/50}.
\]
此式由 \(\lambda\mid U_s, C_tU_t,C_{t'}U_{t'}\) 取公因子得到。在 \(\lambda\ge NR/16\) 时，\(\gcd(s,t,t')\gg\log\lambda\)。每个出现的 \(t\bmod s\) 取代表于 \([1,s]\)，两代表之最大公因数仍至少为原来的 \(\gcd(s,t,t')\)。因而 Green–Walker 定理给整个块至多 \(O(s/\log\lambda)\) 个非空余数类。这些类在 \([1,r)\) 中总共容许 \(O(r/\log\lambda)\) 个标签，已包括类内从未命中的位置。

若 \(K<\lambda<NR/16\)，[同一终点的有理分离](prime-window-lagwise-templates.md)给费用 \(O(N(S/r+1/K+1/P_0))\)。若 \(\log\lambda\ge k^2\)，块内的标签上界与每标签真实起点间距 \(k\) 相乘，给每组 \(O(N/k^3)\)。余下取 \(\lambda\ge NR/16,\ \log\lambda<k^2\)。

**补齐两次真实命中之间的标签。** 略去 \(i=0\)，每组平均损失至多 1。固定 \((q,i)\)，每张表是一种 \(t\bmod s\)。如[斜率与素数筛的证明](prime-window-ramp-factors.md)，先去掉每表的末行及下一标签差 \(sv\) 中 \(v>K\) 的第一行，每个 \((q,i)\) 费用至多 \(S+r/K\)。剩余行若在终点没有另一候选的剩余行，可合计计费 \(N(r-1)\)。每张含有异步长共端点的表只选择一次这样的碰撞。它给出 \(1\le d\le K\)，使**删行前**这张表的全部标签包含在 \(t=t_0+sdn\) 中，\(t_0\) 为其最小标签。用最小、最大真实标签定义跨度 \(0\le n<X\)。令 \(T=10^{qsd}, E_0=i+qt_0, a_0/b=10^{E_0}z\)。已证明对全部中间整数指标都有整数分子
\[
    Q_n=10^i(10^{qt_0}T^n-1),\qquad
    P_n=P_*+(a_0/b)(T^n-1)+(qe/\lambda)n,\qquad e\ne0,
\]
且两个端点是原表的真实行。在固定源上短表 \(X<N^{1/100}\) 至多贡献 \(S N^{1/100}\) 行，归一化为 \(O(N^{1-7/300})\)。

长表的 \(P_n-zQ_n\) 关于 \(n\) 仿射，两端的绝对值都至多 \(2/N\)。又 \(|(z-\sqrt2)Q_{X-1}|\le3/N\)，且 \(0<Q_n\le Q_{X-1}\)。故**每一个**填入的整数分子都有
\[
                         |P_n-\sqrt2 Q_n|\le 5/N.
\]
对 \(n\ge1\)，\(P_n\bmod 10\) 是 \(n\bmod10\) 的仿射函数，因为 \(T\equiv0\bmod10\)，\(b,\lambda\) 都是模 10 单位。末端分子 \(P_{X-1}\) 与 10 互素，因为它是 \(i\ge1\) 的真实既约行。故至少 \(\lfloor(X-1)/10\rfloor\) 个正指标继承末端的模 10 可逆性。各表只补一次，在固定的 \((q,i)\) 下，不同表的这类位置有不同的 \(t\bmod s\)。

**跨度总和与素数数目。** 固定 \((q,t)\)，若两个被计费的位置 \(i<i'\) 相差 \(0<v=i'-i<k\)，则
\[
      |P_{i'}-10^vP_i|\le5(1+10^v)/N<1\qquad(k\ge2).
\]
左边是整数的绝对值，故 \(10\mid P_{i'}\)，矛盾。因此块中每个标签至多承接 \(1+w/k\) 个这样的位置。该块所有补入标签都在上面已计的 \(O(r/k)\) 个标签中。把长表跨度按其至少固定比例个可逆位置计费，再对全部源块求和，得到每一个候选 \(q\) 的长表跨度总和 \(\sum X\ll Nr/k^2\)。最后在每张长表上使用[随尺度变化的乘法阶估计与双根 Selberg 筛](prime-window-order-sieve.md)，对 \(N^{1/100}\le X\le r\) 一致给 \(O(X\log k/k)\) 条真实素数行。加回短表、未碰撞终点和各次删行，除以 \(P_0(r-1)\)，即为 (4)。筛计的是原表中的大素数范数，时间间距计的是补入的模 10 可逆位置，两处无需同一个集合具有素性。

[整数延拓与两个禁根](Formal/DecimalBlocks/PrimeWindowRampFactors.lean) · [补项误差、模 10 单位与填入位置间距](Formal/DecimalBlocks/PrimeWindowRampFill.lean) · [时间块中的有限计数](Formal/DecimalBlocks/PrimeWindowBlockPeriodHeight.lean)

### 提升分母本身的乘法阶给出固定幂节省

保留 \(S=\lfloor N^{1/15}\rfloor\)、\(B\ll N^{1/25}\)。对每条真实行 \(|P-\sqrt2 Q|<1/N\)，取既约相位 \(a/b\)，令 \(z=10^{-i}a/b\)。要求 \((b,10)=1,\ b\mid U_s^2,\ s=s(b)\le S\)，实际截距周期 \(h_t\le B\)，以及 \(|10^i\sqrt2-a/b|\le10^{-qt},\ |P-zQ|\le2/N\)。这里可用前节的规范 \(s\)。一个直接可检验的充分条件是 \(|10^i\sqrt2-a/b|\le 10^{-qt}/N\)。前一节精度更高的父行都满足条件。

令 \(\lambda=b/\gcd(b,U_s)\)，写 \(v=\operatorname{ord}_{\lambda}(10)\)（\(\lambda=1\) 时取 1）。对任何 \(1\le V\le S\)，**每个**候选 \(q\) 上 \(v\ge V\) 的行的组平均满足
\[
 \frac{\#\{(i,t):v\ge V\}}{r-1}
    \ll N\max_{V\le v\le S}\frac{\tau(v)}v.                               \tag{5}
\]
因此对固定 \(0<\varepsilon<1/15\)，\(v\ge N^\varepsilon\) 的部分为 \(O(N^{1-\varepsilon+o(1)})\)，特别地有固定幂节省。这个界逐个步长成立，允许所取的有理相位随原行变化，计数包含合数范数。即使 \(\log\lambda=O(k)\)，仍可按模 \(\lambda\) 的阶使用 (5)。

**固定标签的时间限制。** 在一个长 \(w=\lfloor q/4\rfloor\) 的源块内，分母上界 \(b\le10^{2S}\) 与相位误差经前面有理间距的论证给出同一个 \(z,b,s,\lambda,v\)。固定曾出现过的标签 \(t\)，记
\[
 D_t=\frac{\lambda}{\gcd(\lambda,U_{qt})},\qquad b_c=\frac b{\gcd(b,U_{qt})}.
\]
沿同一个源余数类 \(i=i_0+s j\) 前进时，
\[
 U_{qt}\,10^{i_0+sj}z\equiv U_{qt}\,10^{i_0}z+
                          j\,U_{qt} U_s\,10^{i_0}z \pmod1 .
\]
取 \(i_0\) 为该类在本块的首个实际起点，其相位分子与 \(b\) 互素。这个增量的既约分母正是 \(D_t\)，因为 \(U_s 10^{i_0}z\) 的既约分母为 \(\lambda\)。一个循环恰有 \(D_t\) 个等距点。另一方面，\(D_t\) 等于 \(10^s\) 模 \(b_c\) 的乘法阶：\((10^s)^j-1\equiv jU_s\bmod b\)，所以 \(b_c\mid (10^s)^j-1\) 等价于 \(D_t\mid j\)。于是 \(D_t=h_t/\gcd(h_t,s)\le B\)。

真实截距须落在模一的一个长 \(4/N\) 的弧内。由于 \(4D_t<N\)，该弧至多容纳一个等距点。每个 \(i\bmod s\) 内的合格起点因此只占一个 \(j\bmod D_t\) 类，每标签的行数至多 \(s+w/D_t\ll w/D_t\)，最后使用 \(sD_t\le SB=o(w)\)。单凭此步，\(D_t\ge N^\varepsilon\) 的子表已逐组给出 \(O(N^{1-\varepsilon})\)。

**同一个 \(D_t\) 也限制标签。** 令 \(m=\lambda/D_t=\gcd(\lambda,U_{qt})\)。模 \(\lambda\) 的 \(10^{qt}\) 各幂都同余于 \(1\bmod m\)，至多占 \(D_t\) 个类。因此
\[
 \frac{v}{\gcd(v,t)}=\operatorname{ord}_\lambda(10^{qt})\le D_t .
\]
其中 \(v\mid s<q\)，故素数 \(q\) 与 \(v\) 互素。对固定块求和，有
\[
 \#\text{块内合格行}
 \ll \frac wv\sum_{1\le t<r}\gcd(v,t)
 \le \frac{wr}{v}\sum_{d\mid v}\frac{\varphi(d)}d
 \le \frac{wr\tau(v)}v .
\]
用到 \(\gcd(v,t)=\sum_{d\mid\gcd(v,t)}\varphi(d)\)。按块求和得到 (5)。它继承了每个标签自己的实际时间限制，因此可同时利用来自不同素数幂的乘法阶。

对于前文组平均达到 \(N^{49/50}\) 的大周期分支，(5) 还有一个结构推论。对任意固定 \(\epsilon>0\)，在抽取共同 \(s\) 之前可以删去全部 \(v>N^{1/50+\epsilon}\) 的行，只损失原质量的 \(o(1)\)。于是剩下的真实见证除满足 (3) 外，可同时取
\[
  v\mid s,\qquad v\le N^{1/50+\epsilon},\qquad
  \lambda^2\mid b,\quad \lambda\mid U_v,\quad b\mid U_sU_v.
\]
最后一式来自 \(b=\gcd(b,U_s)\lambda\)。原先 \(U_s^2\) 的深返回因而可换成 \(U_s U_v\) 的深返回：在所抽取的各父行起点，\(\|U_sU_v\,10^i\sqrt2\|\le10^{-cN^{12/25}}\)，因为 \(\log_{10}(U_sU_v)\le2S=o(N^{12/25})\)。其中 \(s\) 仍可全部共用，\(v\) 可逐个起点变化。若再要求 \(v\) 也相同，按 \(v\mid s\) 分组，仅损失 \(\tau(s)=N^{o(1)}\) 倍，仍有 \(N^{47/50-o(1)}\) 个不同原起点的**同一**乘数 \(U_s U_v\) 的深返回。\(v\) 小而 \(\lambda\) 仍大时，真实素数行的总数尚待控制。

### 最后 \(N^{1/3}\) 位可不预先要求相位吻合

式 (4)、(5) 实际都只需在**起点**有下列较弱的精度。保留各自的平方分母、短截距周期及相应原行条件，令 \(D=\lfloor N^{1/3}\rfloor\)。允许各行自行选既约相位满足
\[
                 |10^i\sqrt2-a/b|\le 10^{-(qt-D)},\qquad b\mid U_s^2,\quad s\le S.         \tag{6}
\]
于是 (4) 的真素数计数及 (5) 的大阶计数原样成立。式 (6) 允许相位在终点处被放大的误差达到 \(10^D\)；无须预先检验该处误差或 \(|P-zQ|\)。

取全部候选共用的长 \(w=\lfloor R/8\rfloor\) 的源块。任意两源相位移到较晚的起点，差至多 \(2\cdot 10^{w+D-R/2}\)。两相位分母均至多 \(10^{2S}\)，所以两者若不同就至少相差 \(10^{-4S}\)。由于 \(w+D+4S<R/2-O(1)\)，块内所有相位都给同一个 \(z=10^{-i}a/b\)。对该块入选行中最大的真实终点 \(F\)，(6) 给 \(|10^F(\sqrt2-z)|\le10^D\)。

令 \(L=D+5S+2\)。每条满足 \(E\le F-L\) 的行都有 \(|10^E(\sqrt2-z)|\le10^{-5S-2}\)，故自动满足式 (4) 所用的源与端点精度以及式 (5) 的 \(|P-zQ|\le2/N\)。对于删掉的 \(F-L<E\le F\)，在每个固定 \(q,t\) 上，所有起点都在一个长至多 \(L\) 的区间中；真实既约起点至少相隔 \(k\)，故至多 \(1+L/k\) 个。全组已经除以 \(r-1\)，跨全部源块的删行费用对每个候选均为
\[
                 O\!\left(\frac{N}{R}\left(1+\frac{D+S}k\right)\right)
                     =O(N^{3/5}+N^{14/15}/k).
\]
这小于 (4) 的主项，也被 (5) 的右边吸收，因为 \(v\le S\)。若 \([V,S]\) 中没有可能的阶，则该子类本来就是空的。相位只解释父边前 \(qt-D\) 位时，仍然得到同一个逐组固定幂结论。

### 大阶计数实际只需限制一个可显式计算的分母

式 (5) 连同 (6) 还能去掉短截距周期 \(h_t\le B\) 的假设。直接由 \(\lambda\mid U_s\) 和 \((q,s)=1\) 可知
\[
       D_t=\frac{\lambda}{\gcd(\lambda,10^{qt}-1)}
           =\frac{\lambda}{\gcd(\lambda,10^t-1)} .
\]
对任意 \(m\mid\lambda\)，模 \(m\) 的阶整除 \(s\)，所以 \(m\mid U_{qt}\) 当且仅当 \(m\mid U_t\)。特别地，对同一源块的所有候选 \(q\)，这个整数只由 \(t,\lambda\) 决定。

取所有满足
\[
                      s\,v\,D_t\le NR                                       \tag{7}
\]
的行；较简单的充分条件是 \(D_t\le N^{19/15}\)（允许绝对常数倍的 (7)，不影响式 (5)）。此时实际截距周期 \(h_t\) 可逐行任意。由前一节的删行，仍可只数 \(|P-zQ|\le2/N\) 的行。对每个源余数类，\(D_t\) 个等距点落入长 \(4/N\) 的弧至多有 \(1+4D_t/N\) 个。因而标签 \(t\) 在一个块可占至多
\[
  O\big((1+D_t/N)(s+w/D_t)\big)
     =O\big(s+w/D_t+sD_t/N+w/N\big)
\]
个起点。这里在一个长 \(w/s\) 的区间数每个模 \(D_t\) 类的代表个数，再对至多 \(s\) 个源余数类求和。因 \(sv\le S^2=o(w)\)、\(svD_t\ll Nw\)、\(v<N\)，除 \(w/D_t\) 外的三项均为 \(O(w/v)\)。对其余一项仍用 \(v/\gcd(v,t)\le D_t\) 求和，即得 (5)。因此仅凭平方分母、高阶 \(v\) 和对 \(D_t\) 的 (7)，就有原来的逐组固定幂节省。若原分支有短截距周期，则 \(D_t\le h_t\le B\) 自动满足 (7)。

[源相位、确切模数、逐标签单射和最大公因数之和的 Lean 核验](Formal/DecimalBlocks/PrimeWindowSourceOrder.lean) · [从最晚端点恢复精度与每标签删行的 Lean 核验](Formal/DecimalBlocks/PrimeWindowEndpointTrim.lean)
