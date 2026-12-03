# 每条真素数行的私有素理想、乘法群阶与平衡指数

取 $N=10^k$、$H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$、$H/(2r)<q\le H/r$ 为素数。设 $G=10^q-1$、$d=qt$、$1\le t<r$、$E=i+d$、$Q=10^i(10^d-1)$。每条实际完全既约孤立素数行有 $e=p-\sqrt2 Q$、$1/(10N)\le |e|<1/N$、$z=p+\sqrt2 Q$、$\ell=|p^2-2Q^2|$ 为有理素数。充分大尺度上
$$
              \ell=z|e|\asymp10^E/N,\qquad \log\ell\asymp E,
$$
因为 $E\ge d>H/(2r)\gg k$。记 $\eta=3+2\sqrt2$。本篇在 $\mathfrak l=(z)\subset\mathbb Z[\sqrt2]$ 约化，剩余域为 $\mathbb F_\ell$。这里 $z=0$、$Q$ 可逆、$\sqrt2=-p/Q$。同组公导子 $G\mid Q$ 上则 $z\equiv p$、$Q=0$。两处约化的元素与绝对值尺度分别给出不同的限制。[原始行与公导子](pell-unit-windows.md)

**双生成元阶下界。** 对每一行单独有
$$
 |\langle G\bmod\mathfrak l,\eta\bmod\mathfrak l\rangle|
               \gg \frac{(\log\ell)^2}{q}\gg \frac{E^2}{q}.             \tag{1}
$$
剩余域乘法群是循环群，所以左边也是这两个元素各自阶的最小公倍数。给定 $M\ge1$，满足群阶 $\le M$ 的真实行在每个 $q$ 的组平均至多
$$
                 O\!\left(1+\frac{\sqrt{qM}}{k}\right).                 \tag{2}
$$
特别地，$M=N^{6/5}$ 给 $O(1+N^{4/5}/k)$。每个固定 $0<\epsilon<8/5$，$M\le N^{8/5-\epsilon}$ 给 $O(1+N^{1-\epsilon/2}/k)$。这些是指定小群阶子类的幂次节省。大的私有群阶仍与一条命中相容。

## 单个私有理想的指数盒

若 $G^a\eta^b\equiv1\pmod{\mathfrak l}$ 且整数对 $(a,b)\ne(0,0)$，必要时同时变号使 $a\ge0$。$G^a\eta^b-1$ 是非零代数整数。若它为零，域范数会给 $G^{2a}=1$，继而 $a=b=0$。其范数为
$$
        D=G^{2a}+1-G^a(\eta^b+\eta^{-b}).
$$
由 $\ell\mid D$ 得 $\ell\le |D|\le4 G^{2|a|}\eta^{|b|}$。分别在
$$
       0\le x\le\left\lfloor\frac{\log\ell}{8\log G}\right\rfloor ,
       \qquad
       0\le y\le\left\lfloor\frac{\log\ell}{4\log\eta}\right\rfloor
$$
中取整数。两个不同 $G^x\eta^y$ 同余会给 $|D|\le4\sqrt\ell<\ell$，矛盾。因此所有盒内元素彼此不同，直接得到 (1)。低阶时 $E\ll\sqrt{qM}$，每个固定 $d$ 的原始起点至少相隔 $k$，所以有 (2)。该界无需不同素数行的范数互异。[原行间距](unit-window-lifts.md)

同样想法适用于有更多实际有理因子的群。$G/9>1$ 且 $(G/9,30)=1$，因为 $G/9=1+10+\cdots+10^{q-1}\equiv q\not\equiv0\pmod3$。于是 $G,2,3,5,\eta$ 乘法独立。先对域共轭比较以消去 $\eta$，再用 $G/9$ 的一个素因子消去 $G$，最后比较 $2,3,5$ 进赋值。对五个坐标各给足够小的对数高度预算，$G$ 的宽为 $\asymp (\log\ell)/q$，四个固定底数的宽为 $\asymp\log\ell$；有理负指数移到另一侧后，任一非零差的两个实嵌入乘积仍小于 $\ell$。由此得 $|\langle G,2,3,5,\eta\rangle|\gg E^5/q$。删除 3 给 $|\langle G,2,5,\eta\rangle|\gg E^4/q$。这些界对应各自的增广群。

对 $i\ge1$ 的实际行，这些生成元也都属于私有剩余域的平方子群。$\eta=(1+\sqrt2)^2$；再看 $Q$ 的任意正因子。令 $\sigma\in\{\pm1\}$ 满足 $\sigma\ell=p^2-2Q^2\equiv1\pmod8$。若奇素数 $h\mid Q$，则 $(\sigma\ell/h)=1$。当 $\ell\equiv1\pmod8$ 时 $\sigma=1$；当 $\ell\equiv7\pmod8$ 时 $\sigma=-1$。两种情形的二次互反公式都给 $(h/\ell)=1$，而 $(2/\ell)=1$ 也成立。因此 (1) 及其增广版本同时给出了平方子群内部的阶下界。

## 实际平衡指数的有理表示不能过小

写 $\gamma=z\eta^{-m}=A+B\sqrt2$，取 $\sqrt\ell\le\gamma<\eta\sqrt\ell$。则 $\gamma$ 的两个实嵌入绝对值均为 $O(\sqrt\ell)$，且
$$
       \frac{N\sqrt\ell}{\eta}<\eta^m=\frac z\gamma\le10N\sqrt\ell.
       \tag{3}
$$
若 $\eta^m=u+v\sqrt2$，则 $A=pu-2Qv$、$B=Qu-pv$。精确恒等式为
$$
          Q\eta^m-B=vz,\qquad p\eta^m-A=v\sqrt2\,z.
$$
故在 $\mathfrak l$ 上，$Q\eta^m=B$、$p\eta^m=A$，两个整数 $A,B$ 都有 $O(\sqrt\ell)$ 的大小。这两式保留了实际行、实际 $m$ 以及所选私有平方根。

现在设 $x,y$ 为非零整数，$\ell\nmid y$，且 $\eta^n\equiv x/y\pmod{\mathfrak l}$，其中 $n\ne0$。可先将分数约到最简。$y\eta^n-x$ 的范数是非零整数
$$
          x^2+y^2-xy(\eta^n+\eta^{-n}),
$$
且被 $\ell$ 整除。记 $W=|xy|\ge1$、$T=\eta^{|n|}$。由 $x^2+y^2\le W^2+1$ 和 $\ell\le W^2+1+2WT$ 知
$$
       W\gg\min(\sqrt\ell,\ell/T).
$$
对所有整数偏移 $j$ 且 $m+j\ne0$，这尤其给
$$
       \eta^{m+j}\equiv x/y\pmod{\mathfrak l}
          \quad\Longrightarrow\quad
       |xy|\gg \frac{\sqrt\ell}{N\eta^{|j|}}.                           \tag{4}
$$
$j=0$ 时 $\max(|x|,|y|)\gg\ell^{1/4}/\sqrt N$。若 $\eta^m\equiv G^a$、$a\in\mathbb Z$，则 $E\le2|a|q+3k+O(1)$。目标为 $10^{qt}-1$、$G^t$ 或其倒数时，同理得 $E\le2qt+3k+O(1)$。故在任一 $q$ 中，命中这四个指定目标的全部行组平均至多 $O(1+H/k)$。相应地，$\eta^{2m}\equiv(x/y)^2$ 在剩余域中必有 $\eta^m\equiv\pm x/y$，同样满足 (4)。对 $\eta^{bm}$ 的任意有理目标，直接使用 $T=\eta^{|b|m}$ 的估计在 $|b|\ge2$ 时可能平凡。

对目标 $\pm1$ 还可利用两个不同素理想。若 $\eta^n\equiv h\pmod{\mathfrak l}$、$h\in\{\pm1\}$，则共轭给 $\eta^{-n}\equiv h\pmod{\overline{\mathfrak l}}$。因 $h^{-1}=h$，两个理想都整除 $\eta^n-h$。$\ell>2$ 是分裂素数，两理想互素，所以
$$
           \ell^2\mid \operatorname{Nm}(\eta^n-h),\qquad
           \ell^2\le\eta^{|n|}+\eta^{-|n|}+2\le\eta^{|n|}+3 .
$$
私有域上 $\eta$ 的阶至少 $2\log_\eta\ell-O(1)=4m-O(k)$。对充分大的尺度，(3) 和 $\log\ell\gg q\gg k$ 排除全部 $0<|b|\le3$ 的 $\eta^{bm}\equiv\pm1$。特别地，私有域中 $\eta^m$ 的阶不能是 $1,2,3,4,6$。此外 $\eta^m+\eta^{-m}$ 是 $0$ 与 $\ell$ 之间的整数，所以将私有类 $\xi=\eta^m$ 取 $\xi+\xi^{-1}$ 的最小非负剩余，得到真实的整数迹，足以唯一恢复 $m>0$。

## 随实际指数移动的稀疏关系列表

给定 $C_0$，对每个候选 $q$ 和每个整数 $m$ 指定至多 $L$ 个非平凡整数对 $(a,n)$，其中 $|a|q+|n|\le C_0(m+1)$。各个 $m$ 的名单可以完全不同。统计实际平衡指数为 $m$、在自己的素理想上满足 $G^a\equiv\eta^n$ 的行，则每个 $q$ 的此类组平均至多
$$
                     O_{C_0}(1+NL/r).
                     \tag{5}
$$
取 $L=O(1)$ 得 $O(N^{9/10})$；若 $L=O(N^{1/10-\delta})$ 则得 $O_{C_0}(N^{1-\delta})$。例如可令 $n=m+j$，同时为每个 $m$ 预列少量落在临界区 $|a|q\asymp m$ 的候选指数。$n=bm+j$、$|b|$ 有界时同理。这允许单条关系的高度超过 (4) 的逐行排除门槛。

证明中只要先删 $i<\lceil k/2\rceil+1$ 的行，每个 $d$ 最多损失一条。其余行的绝对素数范数全表不重。[晚期范数的唯一性](unit-window-lifts.md) 对一个具体 $(q,m,a,n)$，把 $G^a\eta^{-n}-1$ 清分母取非零整数范数，所得整数的对数绝对值至多 $O_{C_0}(m+1)$。而 (3) 给实际每个素因子的 $\log\ell\asymp m$，故每个名单项至多容纳 $O_{C_0}(1)$ 条不同的晚行。有 $O(N)$ 个 $m$，最后除以 $r-1$ 即得 (5)。它不要求预先知道哪一个 $m$ 或名单项会实际命中；若每个 $m$ 给出的名单过长，(5) 自身不再产生幂次节省。

若名单对所有候选 $q$ 共用，计费还能再平均一次。具体地，每个 $m$ 预列至多 $L$ 组整数 $(n,x,y)$，其中 $xy\ne0$、$\eta^n\ne x/y$，并满足 $|n|+\log(2+\max(|x|,|y|))\le C_0(m+1)$。对实际私有类检验 $y\eta^n=x$，要求 $\ell\nmid y$。每个固定三元组的非零范数 $\operatorname{Nm}(y\eta^n-x)$ 的对数绝对值仍是 $O_{C_0}(m+1)$。借助跨全部候选的晚期素数范数互异，这时**所有 $q$ 合计**至多 $O_{C_0}(NL)$ 条晚行。任意含正比例候选的集合有 $\gg Y/\log N$ 个成员，故至少半数成员的组平均为 $O_{C_0}(1+N^{1/2}k L)$，隐常数也依赖所保留的比例。在具有 $Y^{1-o(1)}$ 个步长的集合中相应为 $O_{C_0}(1+N^{1/2+o(1)}L)$。例如 $x/y=10^a$ 的指数可随 $m$ 在临界高度附近移动。$G^a$ 随 $q$ 改变时应使用 (5)。

一个无需给定名单的应用，是直接统计实际私有类 $\eta^m\bmod\mathfrak l$ 的乘法阶。给定 $K\ge1$，若此阶至多 $K$，则存在 $1\le b\le K$ 使 $\ell\mid\operatorname{Nm}(\eta^{bm}-1)$。对固定 $m,b$，这个非零整数的对数绝对值为 $O(bm)$，至多含 $O(b)$ 个实际晚期素因子。因此全部候选 $q$ **合计**至多 $O(NK^2)$ 条这样的晚行。每个 $q$ 的组平均至多 $O(1+N^{9/10}K^2)$；在任意指定的正比例候选集中，至少一半 $q$ 的组平均至多 $O(1+N^{1/2}kK^2)$。具体取 $K=N^{1/4-\delta}$、$0<\delta<1/4$，后一上界是 $O(1+kN^{1-2\delta})$。若要求对每一个 $q$ 成立，可取 $K=N^{1/20-\delta}$、$0<\delta<1/20$，得上界 $O(N^{1-2\delta})$。这两个门槛针对实际平衡指数的幂 $\eta^m$，与 (1) 的双生成元群阶有别。

还可在同一批 $q$ 上同时控制所有门槛。给私有阶恰为 $b$ 的每条晚行权重 $1/(b^2(1+\log b)^2)$。每个 $(m,b)$ 桶至多有 $O(b)$ 行，所以全部晚行总权重为 $O(N)$，因为 $\sum_{b\ge1}1/(b(1+\log b)^2)<\infty$。此外，只在 $b\le N$ 上改用权重 $1/b^2$，总权重为 $O(Nk)$。对这两个非负总量分别应用 Markov 不等式，分别保留至少四分之三的候选，再取交集。于是任意指定的正比例候选集中，至少半数 $q$ 对**所有** $K\ge1$ 同时满足
$$
 \text{私有阶至多 }K\text{ 的行的组平均}
    \ll 1+N^{1/2}k K^2\min\{(1+\log K)^2,\,k\}.
$$
$K>N$ 时用全部行的平凡上界即可。若这一候选集内每个 $q$ 的总素数组平均至少 $N^{1-\delta}$，$0\le\delta<1/2$，则上述半数 $q$ 各自至少一半的实际行有 $b\gg N^{1/4-\delta/2}/k$，常数依赖候选比例。这是在同一批 $q$ 上从整个阶分布推出的中位数下界；对仅有 $Y^{1-o(1)}$ 个候选的情形，相应的阶门槛为 $N^{1/4-\delta/2-o(1)}$。

[Lean 核验](Formal/DecimalBlocks/PrimeWindowPrivateUnitOrder.lean)包括从短关系排除到指数盒单射及基数、平衡元的坐标恒等式、有理表示的范数展开、二倍指数的平方目标、自逆剩余在两个共轭上的一致性、固定整数的大素因子数，以及从每个 $(m,b)$ 桶至多 $Cb$ 条实际行推出总数至多 $CUK^2$ 的有限汇总。式 (1)–(5) 的渐近装配、二次互反与私有素理想的解释见本文。
