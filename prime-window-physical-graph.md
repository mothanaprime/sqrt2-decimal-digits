# 全表共用的物理时间顶点与后续真实私有素理想

取 $N=10^k,\ H=\lfloor\sqrt N\rfloor,\ r=\lfloor N^{1/10}\rfloor$，候选素数 $H/(2r)<q\le H/r$。行 $e=(i,E)$ 满足 $0\le i<E<N,\ E-i=qt,\ 1\le t<r$。写 $Q_e=10^E-10^i$，取 $p_e$ 使 $1/(10N)\le|p_e-\sqrt2 Q_e|<1/N$，保留绝对范数 $\ell_e=|p_e^2-2Q_e^2|$ 为素数的行。令 $z_e=p_e+\sqrt2 Q_e=\eta^{m_e}\gamma_e$，$\eta=3+2\sqrt2$，$\sqrt{\ell_e}\le\gamma_e<\eta\sqrt{\ell_e}$。这些行自动完全既约。除去每个滞后的 $i\le k$ 后，整个表中各行的素数两两不同。[同范数的全表唯一性证明](unit-window-lifts.md)

## 一组物理顶点适用于所有步长

圆上的 $N$ 个点 $\{\sqrt2\,10^j\}$，$0\le j<N$，有一个长度 $g\ge 1/N$ 的相邻空隙。在空隙端点切开圆，取统一的 $\theta$ 使 $s_j=\{\sqrt2\,10^j-\theta\}$ 全部落在 $[0,1-g]$。于是
\[
 W_j=\lfloor\sqrt2\,10^j-\theta\rfloor,\qquad Z_j=W_j+10^j\sqrt2,
 \qquad p_e=W_E-W_i,\qquad z_e=Z_E-Z_i.                         \tag{1}
\]
实误差为 $s_i-s_E$，因为跨过切口的另一条连接弧至少有长度 $g$。式 (1) 也适用于任意两物理时刻间绝对值小于 $1/N$ 的近整数位移。每条素数边的 $p_e$ 是奇数，所以同一张物理图由 $W_j\bmod 2$ 染成二部图。对任何 $P\mid 10^q-1$，本组边还具有 $W_E\not\equiv W_i\pmod P$。

以下用 $\pi$ 同时标识一条较晚的真实行，写 $E_\pi,M_\pi=m_\pi,\ell_\pi$，选 $\ell_\pi$ 上的任一私有素理想 $\mathfrak p$。有 $\ell_\pi\asymp10^{E_\pi}/N$ 及 $\log\ell_\pi\asymp E_\pi$，因为 $E_\pi\ge q\gg k$。对所有 $j\le E_\pi-k-C$，$Z_j\bmod\mathfrak p$ 两两不同，且在另一素理想也两两不同，这里 $C$ 为绝对常数。事实上对 $u<v$，$|\overline{Z_v-Z_u}|=|s_u-s_v|<1$，$|Z_v-Z_u|\ll10^v$，所以非零整数 $|\mathrm{Nm}(Z_v-Z_u)|<\ell_\pi$。此处所有窗口和连通分量都使用 (1) 的同一组顶点。

## 每一个较晚私有域对早行的排除区间

存在绝对常数 $C_0$，若一条早行 $e$ 满足 $E_e\le E_\pi-2k-C_0$，则
\[
           \gamma_e\ne\eta^a\pmod{\mathfrak p}\qquad (|a|\le M_\pi).    \tag{2}
\]
若两条不同的早行 $e,f$ 满足 $i_e,i_f>k$，置 $D=E_\pi-\max(E_e,E_f)\ge C_0$，则还有
\[
       \gamma_e\ne\eta^a\gamma_f\pmod{\mathfrak p}
          \quad\text{只要}\quad \eta^{|a|}\le 10^{D}/C_1,                \tag{3}
\]
其中 $C_1$ 为绝对常数。这同时适用于所有的早行对和每个符合距离条件的真实私有域。

证明用两个嵌入。设 $x,y$ 是平衡代表或 1，$L_x=|\mathrm{Nm}(x)|,L_y=|\mathrm{Nm}(y)|$。当二者绝对范数不同时，$x-\eta^a y$ 非零，且
\[
  0<|\mathrm{Nm}(x-\eta^ay)|
       \le L_x+L_y+2\eta^2\sqrt{L_xL_y}\,\eta^{|a|}.                  \tag{4}
\]
这里展开时保留了两个纯范数项，$\overline{\eta^a}=\eta^{-a}$。取 $y=1$，由 $\eta^{M_\pi}\ll\sqrt{N10^{E_\pi}}$，混合项至多为绝对常数乘 $10^{(E_e+E_\pi)/2}$。所设 $2k+C_0$ 的时间差使 (4) 小于 $\ell_\pi$，得到 (2)。取两个真正早行并用其范数互异，(4) 至多为 $C 10^{-D}(1+\eta^{|a|})\ell_\pi$，得到 (3)。抵达时刻相差 $D$ 的两个时间段间，所有早行的短单位轨道因此在每个晚域内互相分离。

## 早期真实四圈的整段私有单位排除

取同一候选的一个真实矩形，源为 $i,i'$，端为 $u,v$，四条边的早起点均大于 $k$。令
\[
  \Gamma=\frac{\gamma_{iu}\gamma_{i'v}}{\gamma_{iv}\gamma_{i'u}},\qquad
  L=\max(u,v).
\]
四个互异真素数给 $|\mathrm{Nm}(\Gamma)|\ne1$。下面可合计所有候选中的晚行，每个端点 $E_\pi\ge L$，并要求晚行的素数与四个早素数不同。对任意固定 $C>0$ 和整数 $K\ge1$，存在以下任一碰撞的**不同晚素数**合计为
\[
 \#\{\ell_\pi:\ \Gamma^b=\eta^a\!\pmod{\mathfrak p},\ 1\le b\le K,
                              \ |a|\le C E_\pi\}\ \ll_C N K^2.        \tag{5}
\]
若另有 $|a|\le A$，右边可改为 $O_C((1+\min(A,N))K^2)$。若只问有理交比 $|\mathrm{Nm}(\Gamma)|$ 的乘法阶是否至多 $K$，至多 $O(K^2)$ 个晚素数可有此性质。

为证写 $\Gamma=X/Y$，其中 $X,Y$ 为两条相应平衡代表的乘积。若出现所述同余，$\ell_\pi$ 整除非零整数 $|\mathrm{Nm}(X^b-\eta^a Y^b)|$，其对数为 $O(bL+|a|)$。非零性来自 $|\mathrm{Nm}(X)|\ne|\mathrm{Nm}(Y)|$。固定 $a,b$，所有符合条件的晚素数均有 $\log\ell_\pi\gg_C\max(L,|a|)$，故至多 $O_C(b+1)$ 个不同素数。分桶求和给 (5)。有理交比直接清分母取 $|\mathrm{Nm}(X)|^b-|\mathrm{Nm}(Y)|^b$ 的素因子，不需对 $a$ 求和。若矩形换作单个早行，单行版本 (5) 亦成立。

更一般地，固定 $h$ 个边不交的早期真实四圈，比值记作 $\Gamma_1,\ldots,\Gamma_h$。对 $\max |b_j|\le B$ 的非零整向量以及整段 $|a|\le C E_\pi$，碰撞 $\prod_j\Gamma_j^{b_j}=\eta^a\pmod{\mathfrak p}$ 的晚素数至多 $O_{C,h}(N B^{h+1})$ 个。边不交和素数互异保证绝对范数在有理乘法群里独立。对固定向量清除分母，得到非零范数，对数为 $O_h(BL+|a|)$，其中 $L$ 为这些早圈的最晚时刻。取并即得。

## 稠密整组会迫使什么

设有 $U\ge1$ 个候选，总共至少有 $cUrN^{1-\delta}$ 条上述真实素数行，$0<\delta<1/20$，$c>0$ 固定。按终点排序，取首尾两个四分之一。每个终点至多有 $Ur$ 条，去掉 $i\le k$ 只损失 $O(Urk)$，故早、晚两批各有 $\gg UrN^{1-\delta}$ 条不同素数行，且两批所有终点间的时间差 $\gg N^{1-\delta}$。由 (2)、(3)，每个晚私有域内，全部早期代表均避开 $\eta^{[-M_\pi,M_\pi]}$，并且每个早期代表平移一段长度 $c' N^{1-\delta}$ 的单位指数后，这些轨道段两两不交。取 $c'$ 足够小。单个轨道段内亦互异：若 $\eta^a=1\pmod{\mathfrak p}$，则 $0<|\mathrm{Nm}(\eta^a-1)|\ll\eta^{|a|}$ 对非零 $a$ 成立，短段内仍小于 $\ell_\pi$。

在早批的每个候选内按时间模 $q$ 分列，起点按连续 $r$ 个标签切窗，附上全部可能终点。由早批真实边形成的四圈数 $T$ 满足
\[
                 T\gg U N r^3 N^{-4\delta}.                             \tag{6}
\]
为核对阈值，窗数 $B_0\ll UN/r$，每窗任一侧有 $O(r)$ 个顶点。对早边总数 $M\gg UrN^{1-\delta}$，各终点度数 $d$ 给 $\sum\binom d2\gg M^2/(B_0r)$。该和又等于所有同窗源对的共同邻居数 $c_{ij}$ 之和。源对不超过 $O(B_0r^2)$ 个，平均共同邻居数 $\gg rN^{-2\delta}\to\infty$。再次用凸性得 $T=\sum\binom{c_{ij}}2\gg M^4/(B_0^3r^4)$，即 (6)。每条边只进一个起点窗，所计矩形没有跨窗重复。

对每个早圈应用 (5)，再按晚私有素数平均。存在一个**同一真实晚私有素理想**，使至少
\[
           1-O_C\!\left(\frac{NK^2}{UrN^{1-\delta}}\right)            \tag{7}
\]
比例的 $T$ 个真实早圈，同时在整个 $|a|\le CE_\pi$ 和 $1\le b\le K$ 区间内满足 $\Gamma^b\ne\eta^a\pmod{\mathfrak p}$。取 $C$ 为固定大常数便包括真实的 $[-M_\pi,M_\pi]$。对单组 $U=1$，取 $K=\lfloor N^{(1/10-\delta)/2-\epsilon}\rfloor$，失配比例下界是 $1-O(N^{-2\epsilon})$。若全部 $\asymp H/(r\log N)$ 个候选都稠密，可将 $K$ 提至 $\lfloor N^{(1/2-\delta)/2-\epsilon}\rfloor$，损失为 $O(N^{-2\epsilon}\log N)$。同一素理想还可使除 $O(S^2/(UrN^{1-\delta}))$ 比例外的真实早圈有理范数交比均具乘法阶 $>S$，只需在平均时把两种例外除以各自预算后相加。例取 $U=1$，$S=\lfloor N^{(11/10-\delta)/2-\epsilon}\rfloor$，指数可超过 $1/2$。

对固定 $h$，$(1-o(1))T^h$ 个有序早期四圈组边不交，因为任意一条早边至多属于 $O(r^2)$ 个所计矩形，而 $r^2=o(T)$。在 (7) 中把 $NK^2$ 换作 $NB^{h+1}$ 就得到多圈同时排除一切短向量与整段单位指数的结果，可在一个真实晚私有域中对 $1-o(1)$ 比例的早期圈组成立。

## 一个适用于每个晚私有域的四圈估计

设早批全体时刻都早于某个枢轴的 $E_\pi-k-C$，使用 (1)。固定三个物理顶点 $i,i',u$，四圈的原始交比
\[
  R(v)=\frac{(Z_u-Z_i)(Z_v-Z_{i'})}{(Z_u-Z_{i'})(Z_v-Z_i)}
\]
是 $Z_v$ 的分式线性单射，在 $\mathfrak p$ 下对全部真实共同邻居 $v$ 保持单射。又 $R(v)=\eta^{\Delta m}\Gamma(v)$，$|\Delta m|\le2$。事实上固定同一终点 $u$ 后，两行的 $z$ 比为 $1+O(10^{-q})$，绝对实误差之比不超过 10，故 $\log_\eta(z/\sqrt\ell)=(\log_\eta z-\log_\eta|\bar z|)/2$ 的差小于 1。取整后至多差一。

于是对每个满足 (6) 的早批和**每一个**这样的晚私有域，$|a|\le A,1\le b\le K$ 中出现 $\Gamma^b=\eta^a\pmod{\mathfrak p}$ 的真实四圈，在早批所计四圈中的比例至多
\[
                O\!\left(\frac{(A+1)K^2 N^{2\delta}}r\right).          \tag{8}
\]
固定源对和第一个共邻 $u$，可用的 $v$ 至多 $O((A+1)K^2)$ 个。每个 $a,b,\Delta m$ 的等式对单射变量 $R(v)$ 是非零 $b$ 次多项式。把这些界按 $(i,i',u)$ 汇总，至多为 $O((A+1)K^2\sum c_{ij})$。另一方面由 Cauchy–Schwarz、$T=\sum\binom{c_{ij}}2$ 和平均 $c_{ij}\to\infty$，有 $\sum c_{ij}\ll\sqrt{B_0r^2 T}$。代入 (6) 即得 (8)。这项结论用到特定的物理分母及真正两侧平衡指数。式 (7) 可在一个后选的真实域内检验更长的整段单位指数。

这些结论均直接计入原表及原表所生四圈。早行代表在晚行私有域的排除，尚未迫使晚行自身的单位指数落出其专属窗口，故仍缺少 $O(N^{1-\delta})$ 的整组命中上界。[Lean 核验的切口提升、交比单射、范数与计数引理](Formal/DecimalBlocks/PrimeWindowPhysicalGraph.lean)
