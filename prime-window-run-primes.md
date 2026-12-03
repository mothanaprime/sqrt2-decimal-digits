# 周期段内共用一个端点的真实素数行

令 $N=10^k$、$H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$、$Y=H/r$，候选素数步长为 $Y/2<q\le Y$。考虑原表上的完全既约孤立内点 $i\to E=i+qt$，$1\le t<r$，其绝对范数 $|p^2-2(10^E-10^i)^2|$ 确为素数。这里只取带有最小周期 $s=k+1$ 的平行矩形模板的行。以下取明确的无穷多个尺度
$$
             s=k+1=\operatorname{lcm}(1,\ldots,m),\qquad m\to\infty .
$$
可只保留使 $s$ 增大的 $m$。固定 $q$ 时，行数除以 $r-1$ 称为组平均，记 $\mathbb E_q$ 为在所有候选素数步长上再平均。此前沿起点方向筛去合数，得到这类单行的组平均 $O(N/(k^2\log m))$，其中 $\log m\asymp\log\log k$。[模板定义及单行筛](prime-window-template-fourier.md)

**有邻行的真素数行。** 固定共用左端或共用右端两种选择之一。$D_q(M)$ 记具有另一条同组、同端点的最小模板真素数行，且标签满足 $0<|t'-t|\le sM$ 的原行组平均。对一切整数 $1\le M\le r/s$，一致地有
$$
 D_q(M)\ll \frac{MN}{k^2(\log m)^{3/2}},\qquad
 \mathbb E_q D_q(M)\ll \frac{MN}{k^2(\log m)^2}.                    \tag{1}
$$
例如取 $M=\lfloor(\log m)^{1/4}\rfloor$，每个候选 $q$ 上此类单行至多 $O(N/(k^2(\log m)^{5/4}))$，平均步长上至多 $O(N/(k^2(\log m)^{7/4}))$。邻行的偏移及位置均由真实素数表决定。

**固定若干标签偏移。** 令 $\mathcal H$ 是含有 $0$ 的固定整数集合，$J=|\mathcal H|\ge1$。只计满足同端点的所有标签 $t+sh$（$h\in\mathcal H$）均在原范围且都是真素数行的锚行，其组平均记为 $D_q(\mathcal H)$。则
$$
 D_q(\mathcal H)\ll_{\mathcal H}\frac{N}{k^2(\log m)^{(J+1)/2}},
 \qquad
 \mathbb E_q D_q(\mathcal H)
       \ll_{\mathcal H}\frac{N}{k^2(\log m)^J}.                        \tag{2}
$$
此处跨组能多筛一层，是因为同一个有理模板规定了所有步长在每个筛素数处的两个禁根。对某些偏移已有严格排除。例如在任意满足 $6\mid s=k+1$ 的充分大尺度，锁定任一真实左端或右端的 $t,t+s,\dots,t+5s$ 六条最小周期行不可能全为素数。

若 $1\le M\le m$，逐个 $q$ 的 (1) 可加强为
$$
 D_q(M)\ll\frac{N}{k^2}\left(
     \frac{M}{(\log m)^2}
     +\frac{\sqrt{\log\log(10M)}}{(\log m)^{3/2}}\right).             \tag{5}
$$
例如 $M=\lfloor(\log m)^{2/3}\rfloor$ 时，每个候选 $q$ 均有 $D_q(M)\ll N/(k^2(\log m)^{4/3})$。这里允许的标签间隔比周期大一因子 $(\log m)^{2/3}$。

## 固定左端或右端的仿射递推

设 $\zeta$ 为该行模板，$[u,v]$ 为它在所有组中的包络，$L=v-u$。各包络长 $\gg Y$，总长 $O(N)$，包络个数 $O(N/Y)$。共用一个左端或右端的行有相同模板，因为两个包络的交集至少长 $Y/2$，而两个不同模板的包络至多重叠 $2s+O(1)$ 位。取 $U=10^s-1$、$A=U10^u\zeta\in\mathbb Z$、$n=i-u$、$d=qt$、$X=10^{n+d}-10^n$、$Q=10^u X$。有号修正 $C=Up-AX$ 满足 $9\mid C$ 且 $0<|C|<30$。整对起止相位 $(x,y)=(n,n+d)\bmod s$ 固定后，$C$ 也固定，因为其模 $U$ 的值已确定。每个模板一共只有 $O(1)$ 个可用相位对，包括 $E=v$。对 $E<v$，有 $C=\pm9$，至多两对且若有两对，它们是 $(x,y),(y,x)$、$x\ne y$。因此固定一个端点以后，所有内部行只用同一个相位对。全包络的每行都有 $(s,d)=1$，因为 $10^{(s,d)}-1$ 整除非零 $C$ 且 $|C|<30$。[相位与模板包络的证明](prime-window-template-fourier.md)

在一个相位对上固定任一端点和候选 $q$，标签是单个剩余类 $t=t_0+s w$。取 $\ell\ge7$、$\ell\equiv1,7\bmod8$、$\ell\mid U$、$\ell\nmid C$、$\ell\ne q$。模 $\ell$ 下，$AX\equiv-C$ 保证 $A$、$Q$ 均非零。递增 $w$ 时，$Q$ 固定；$p$ 每次增加 $B_\ell q$，其中
$$
         B_\ell=A10^y\bmod\ell\quad(\text{固定左端}),\qquad
         B_\ell=A10^x\bmod\ell\quad(\text{固定右端}).                   \tag{3}
$$
固定左端时，用 $(X_1-X)/U=10^{n+d}\sum_{j=0}^{q-1}10^{sj}$；固定右端时用 $(X_1-X)/U=10^{n-qs}\sum_{j=0}^{q-1}10^{sj}$。物理包络内相邻的合格参数满足这些等式，越出端点的部分可按仿射递推在有限域中延拓来作上界。取 $\rho^2=2\bmod\ell$。在每个相位上，$\rho Q$ 与 $-\rho Q$ 非零且互异，真实素数行必须避开 $p$ 的这两个值，因为实际绝对范数 $\gg10^{Y/2}/N$，大于所用 $\ell$。

于是对任一单独实际端点，若 $\mathcal P$ 是这些素数的一池、$P=\prod_{\ell\in\mathcal P}\ell$，每个相位对的素数标签数至多
$$
             \left(\frac{r}{s}+P\right)
                 \prod_{\ell\in\mathcal P}(1-2/\ell)
$$
的常数倍。这个界允许任意合格的分裂素数池。特别地 $\ell=7$ 与 $6\mid s$ 时，$C$ 可取的 $\pm9,\pm18,\pm27$ 均非零模 7。固定相位的每七个标签商中恰有两个禁类，所以六个不同模 7 的偏移不能全为素数。在上述六个偏移中相位自动相同，包括位于包络末端的行。

## 跨步长的精确局部比例

取 $\mathcal P=\{31\le\ell\le m:\ell\equiv1,7\bmod8,\ \ell\text{ 为素数}\}$，于是 $P\mid s$，$\ell-1\mid s$ 保证 $\ell\mid U$。对固定模式可舍去有限个素数，使 $\mathcal H$ 在每个 $\mathbb F_\ell$ 中均有 $J<\ell$ 个不同的像。固定 $q$、模板、相位与端点。若用 $p$ 本身作参数，则 $J$ 条行在 $\ell$ 处的禁类正是
$$
 (\rho Q-B_\ell q\mathcal H)\ \cup\
       (-\rho Q-B_\ell q\mathcal H).
$$
这个并集的大小记为 $\nu_\ell(q)$。每个集合有 $J$ 个元素；它们若相等，非空真子集就对非零平移 $2\rho Q$ 不变，与 $\mathbb F_\ell$ 的加法群为素数阶矛盾。所以 $\nu_\ell(q)\ge J+1$。

当 $q\bmod\ell$ 遍历所有非零类，$w\bmod\ell$ 遍历全域时，两个禁止的**偏移**均匀遍历全部 $\ell(\ell-1)$ 个有序互异对。事实上，写 $p(w+h)=d_0+B_\ell q h$。固定 $q$ 时 $d_0$ 随 $w$ 取遍全域；任给互异 $h_+,h_-$，满足 $d_0+B_\ell q h_\pm=\pm\rho Q$ 的斜率和截距唯一，且斜率非零。尽管原先 $t_0$ 依赖 $q$，它只平移可自由取值的截距。因此有精确平均
$$
  \frac1{\ell-1}\sum_{q\in\mathbb F_\ell^\times}
     (1-\nu_\ell(q)/\ell)
     =\frac{(\ell-J)(\ell-J-1)}{\ell(\ell-1)}.                         \tag{4}
$$
$B_\ell,Q\bmod\ell$ 只依赖模板和相位，和 $q$ 无关，这是可先对 $w$ 再对候选素数 $q$ 平均的条件。

中国剩余定理使每 $P$ 个 $w$ 的存活比例恰为 $V(q)=\prod_{\ell\in\mathcal P}(1-\nu_\ell(q)/\ell)$。由于 $P\le s\ll r/s$，向上补齐周期只损失绝对常数。固定模板与相位，左端或右端有 $O(L/s)$ 种可能，故每个 $q$ 的锚行至多 $O((L/s)(r/s)V(q))$ 条。各端点的 $Q,B_\ell$ 在锁定相位后模 $\ell$ 均相同。把步长按模 $P$ 的可逆类分组，Brun–Titchmarsh 给每类至多 $O(Y/(\varphi(P)\log Y))$ 个候选素数，因为 $P\le k+1$、$Y\asymp N^{2/5}$。所有候选总数 $\asymp Y/\log Y$，所以 $\mathbb E_q V(q)$ 至多为全部可逆类上均匀平均的绝对常数倍。此均匀平均由 CRT 与 (4) 恰为各局部式 (4) 的乘积。[Montgomery–Vaughan，Brun–Titchmarsh 不等式](https://www.cambridge.org/core/journals/mathematika/article/abs/large-sieve/2B0269C6D6662EED351C6C06AA8D62ED)

两个模 8 剩余类的素数倒数和为 $\frac12\log\log m+O(1)$。逐 $q$ 时用 $\nu_\ell(q)\ge J+1$；平均时 (4) 是 $1-2J/\ell+O_J(\ell^{-2})$。乘积分别至多 $O_{\mathcal H}((\log m)^{-(J+1)/2})$ 与 $O_{\mathcal H}((\log m)^{-J})$。合计每模板 $O(1)$ 个许可方向以及 $\sum L=O(N)$，再除以 $r-1$，即得 (2)。[Williams，等差数列的 Mertens 定理](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

## 邻行间隔可以由数据决定

取 $\mathcal H=\{0,h\}$、$h\ge1$。若 $\ell\nmid h$，以上局部式有 $J=2$；若 $\ell\mid h$，两偏移相同，只剩 $1-2/\ell$。和 $J=2$ 的乘积上界比较，无论逐 $q$ 或平均 $q$，额外支出均至多
$$
                  W(h)=\prod_{\substack{\ell\in\mathcal P\\\ell\mid h}}
                            (1+4/(\ell-3)).
$$
对每个 $M\ge1$ 都有 $\sum_{h\le M} W(h)\ll M$。展开有限乘积并按每个平方自由除数 $d$ 的倍数收费，得到平均至多 $\prod_{\ell\ge31}(1+4/(\ell(\ell-3)))<\infty$，其中只需遍历素数。因此对所有 $1\le h\le M$ 求和保留了 (1) 的两个对数指数，交换锚行位置至多多计两次。

对于固定真实端点，若两行都在包络内部，其唯一相位迫使 $q(t'-t)\equiv0\bmod s$，因而 $t'-t=sh$。若固定右端就是包络末端，每个模板至多 $r-1$ 条这样的锚行，组平均合计 $O(N/Y)$。若固定左端并有一行抵达末端，每模板每组至多 $r-1$ 种这样的起点；对每个起点，范围 $0<|t'-t|\le sM$ 内的其他内部行只有一种标签剩余类，故至多 $O(1+M)$ 条。所有此类锚行的组平均为 $O(MN/Y)$，被 (1) 吸收。至此 (1) 允许任意相位、任意数据选定的近邻。

**同一组中例外偏移的总费用。** 对固定模板、相位和 $q$，以四个不同禁类的基数因子 $V_*=\prod_{\ell\in\mathcal P}(1-4/\ell)\asymp(\log m)^{-2}$ 为基准。若 $h=0\bmod\ell$，实际局部因子与基准之比为 $1+2/(\ell-4)$；若 $h=\pm a_\ell\bmod\ell$，则该比为 $1+1/(\ell-4)$，其中 $a_\ell=2\rho Q/(B_\ell q)\ne0$；其余类的比为 1。对 $\ell\le M$ 的这些比取乘积，记为 $A_h$。不论各个 $a_\ell$ 如何选定，$\sum_{h\le M}A_h\ll M$。展开乘积后，一个平方自由除数 $d$ 的非恒定项至多有 $3^{\omega(d)}$ 个模 $d$ 的剩余类，每类区间内至多 $M/d+1$ 项，且系数至多 $\prod_{\ell\mid d}2/(\ell-4)$。两部分收费分别至多
$$
 M\prod_{\ell\le M}\left(1+\frac6{\ell(\ell-4)}\right)\ll M,\qquad
 \prod_{\ell\le M}\left(1+\frac6{\ell-4}\right)
       \ll (\log(2M))^3\ll M ,
$$
两乘积均只取池中的素数。还需要单个 $A_h$ 的上界。每个 $\ell\le M$ 先付一个 $1+1/(\ell-4)$，其乘积 $\ll\sqrt{\log(2M)}$。在 $\ell\mid h$ 处另付 $1+1/(\ell-3)$。对 $\ell\le\log(10M)$ 用分裂素数的 Mertens 公式，对更大的 $\ell\mid h$ 用它们的数目至多 $\log M/\log\log(10M)$，得
$$
             \max_{1\le h\le M} A_h
                 \ll\sqrt{\log(2M)\,\log\log(10M)}.
$$

剩下的 $\ell>M$ 在 $1\le h\le M$ 内没有零类，每个 $\ell$ 只有至多两个 $h$ 被收费。令 $z_h$ 为这些大素数对第 $h$ 项收取的对数费用，令 $Z=\sum_{\ell>M}\log(1+1/(\ell-4))$，其中 $\ell\in\mathcal P$。则 $0\le z_h\le Z$ 且 $\sum_{h\le M}z_h\le 2Z$。由凸性 $e^{z_h}-1\le(z_h/Z)(e^Z-1)$，$Z=0$ 时直接取零，故
$$
 \sum_{h\le M}A_he^{z_h}
      \le \sum_{h\le M}A_h+2\max_{h\le M}A_h(e^Z-1)
      \ll M+\sqrt{\log m\,\log\log(10M)} .
$$
最后一步用 $e^Z\ll\sqrt{\log m/\log(2M)}$，只需 $1\le M\le m$。乘回 $V_*$，再作同样的包络、边缘计费，便得到逐个步长的 (5)。

还可将 **端点和标签 $t$ 都固定**，只改变候选素数 $q$。每个允许方向只能取 $q\equiv q_0\bmod s$ 的一个可逆类，因为 $(s,t)=1$。将 $q$ 增加 $s$，在该方向上 $p$ 增加 $B_\ell t\bmod\ell$，它非零，因为全部 $\ell\mid s$。于是在模 $sP$ 的 $P$ 个提升类中，只剩 $P\prod(1-2/\ell)$ 类。$\varphi(sP)=P\varphi(s)$，$sP\le s^2$，再次使用 Brun–Titchmarsh 得到该端点、该 $t$ 上有真实最短模板素数行的候选 $q$ 总数
$$
                     \ll \frac{Y}{\varphi(s)\log Y\,\log m}.
$$
此处 $\zeta$ 对各步长统一，因为端点已固定。全文统计的每条实际行都保留原分母；计数时补出的周期格点仅用于上界。(1) 要求同端确有另一条邻行，尚未给稀疏占用部分的幂次估计。

## 同时向两个端点延伸

固定正整数 $h$。在上述 $s=\operatorname{lcm}(1,\ldots,m)$ 的尺度上，若锚行 $i\to E$ 和两条较长行 $i\to E+qsh$、$i-qsh\to E$ 都是同组的真实最小模板素数行，则这种锚行的组平均逐 $q$ 为
$$
        O_h\!\left(\frac{N}{k^2(\log m)^{9/4}}\right);
$$
对候选 $q$ 的均值为 $O_h(N/(k^2(\log m)^3))$。三条边共用同一模板及同一有序相位，两条延伸都把标签从 $t$ 增至 $t+sh$。模池素数 $\ell\nmid h$，从锚行的 $p$ 出发，三个分子移位除以非零公因子 $A10^xqh$ 后为 $T_\ell=\{0,1,z\}$，其中 $z=10^{d}\bmod\ell$。$z$ 的阶等于 10 的阶，因为 $(d,s)=1$，这个阶整除 $s$ 且大于二（$\ell\ge31$ 不整除 $10^2-1$）。所以 $T_\ell$ 有三个不同元素，且 $z\ne-1$。

在池中满足 $(5/\ell)=-1$ 的素数处，$10$ 为二次非剩余，$d$ 为奇数，所以 $z$ 是非平方，而 $2,1/2$ 都是平方。三个不同点 $\{0,1,z\}$ 构成三项等差数列只可能有 $z=-1,2,1/2$。故在这些素数处 $T_\ell$ 的六个有向非零差互异，它和任一非零平移至多交一点。于是两个禁根对应的两个三元集合至少给五个禁类。其余池素数仍有至少四个禁类。这两批素数各占全部素数的四分之一，由模 40 的固定可逆类和二次互反律即知。Mertens 的指数是 $(5+4)/4=9/4$。平均 $q$ 时，各 $\ell$ 处 $T_\ell$ 只依赖模板相位，仍可在 (4) 中独立使用各自的三元集，故指数为三。丢去有限多个 $\ell\mid h$ 只改变常数。

**所有尺度的完整方阵排除。** 现在取任意充分大的 $k$ 和 $s=k+1$，并预设一个候选 $q$。考虑起点 $i-aqs$ 和终点 $E+bqs$ 间的全部边，其标签为 $t+(a+b)s$。要求所述起点、终点及标签都在原始范围内。若 $s$ 为偶数，$0\le a,b<3$ 的九条边不能全是真实最小模板素数行。若 $s$ 为奇数，$0\le a,b<9$ 的八十一条边不能全是真实最小模板素数行。假设整张方阵存在，由共用端点的唯一性，每条边属于同一模板；各相位不变，故 $C$ 亦不变，末端无需删除。

若 $6\mid s$，$\ell=7$ 可用 (3)。因为 $(d,s)=1$，$z=10^d\bmod7$ 在 $3,5$ 中取值。各格点的分子移位是 $A10^x q(a+zb)\bmod7$。$z=3$ 时 $0\le a<3,\,0\le b<2$ 已给六种不同剩余；$z=5$ 时 $0\le a<2,\,0\le b<3$ 也给六种。只有五种分子剩余能避开两个不同禁根。因此这两个方向对应的六边矩形已可排除。

其余偶数 $s$ 满足 $(s,6)=2$，故 $7\nmid U$，且 $d$ 为奇数。模 7 的 $10^{qs}$ 有三阶，起止端的三种幂分别遍历平方陪集 $\{1,2,4\}$ 及其负陪集，次序可以交换。于是九个 $X$ 的支持集是 $\pm(\{1,2,4\}+\{1,2,4\})=\mathbb F_7^\times$。在 $\ell=7$，以及下述 $\ell=17$，$C\in\{\pm9,\pm18,\pm27\}$ 都非零。当 $\ell\nmid U$ 时，取 $\rho^2=2$，恒有
$$
 U^2(p^2-2Q^2)
     =(C+(A+\rho U10^u)X)(C+(A-\rho U10^u)X)\pmod\ell .
$$
两个斜率相异，至少一个非零，故有一个非零 $X$ 使该范数为零。

若 $s$ 是奇数，$10\bmod17$ 的阶为 16（$10^8\equiv-1\bmod17$），且 $\sqrt2\equiv6\bmod17$。因此 $17\nmid U$，$10^{qs}$ 同样有十六阶。固定 $0\le a,b<9$ 时，左端幂、右端幂各有九种互异剩余。在十七元域内任意平移后一对九元集总相交，所以它们的差集是整个域，必含上述非零根。这些排除针对规定步距 $qs$ 的完整方阵，不能直接约束任意短侧长或任意缺边的矩形。

[Lean 源码](Formal/DecimalBlocks/PrimeWindowRunPrimes.lean)核验周期几何和的约化、两禁根相异，以及任意有限域中给定允许偏移集时，所有非零斜率和全部截距的精确有序计数。这给出 (4) 的有限核心。模块还核验三项等差位置的比值、模七的两个六边矩形及平方陪集和集。CRT、包络求和、Brun–Titchmarsh 与 Mertens 的调用采用书面证明。
