# 二次无理数的数位变化下界提高到对数的 9/4 次方除以二重对数平方

固定整数底 $b\ge2$ 和任意实二次无理数 $x$。记 $d_i$ 为它的第 $i$ 位小数。对所有充分大的 $N$，
$$
 \#\{1\le i<N:d_i\ne d_{i+1}\}
 \gg_{x,b}\frac{(\log N)^2}{\log\log N}.                       \tag{1}
$$
局部地，对任意固定 $0<\theta<1$，可只计 $N^\theta\le i<N$ 的变化，常数再依赖 $\theta$。这个证明只用整数范数、截断与一维距离的计数。下面给出更局部、对有符号展开也适用的版本。末节式 (8) 再用定量子空间定理，将下界提高到 $(\log N)^{9/4}/(\log\log N)^2$。

在十进制 $\sqrt2$ 的[端点问题](endpoint-frobenius-phases.md)中，这直接限制 0、9 两字之外的例外和相邻变化数之和。它仍容许这个量是 $N^{o(1)}$，也没有规定变化时出现哪一个十进制数字。

## 直线上只有线性多个距离尺度

设 $P$ 有 $k$ 个不同实点。只看 $t=3^j$，其中 $j$ 为整数。若 $P$ 内有两点距离落在 $(t,3t]$，则将 $P$ 排序后，所有长度至多 $3t$ 的相邻间隔之和大于 $t$。故有这种距离的尺度数至多
$$
 \sum_t \frac1t\sum_{\text{相邻间隔 }g\le3t}g
 \le \tfrac92(k-1).                                           \tag{2}
$$
这里每个间隔从 $t\ge g/3$ 起贡献几何级数。后面出现的是一对位置的和与一个指定位置之差。把一份位置集绕指定位置的一半反射，就能用 (2)，无需按所有点对付费。

## 每个非零位置之前的间隙

设 $\alpha=\sum_{i\ge0} a_i b^{-i}$ 是实二次无理数，$a_i$ 是一致有界的有符号整数，$A=\{i:a_i\ne0\}$。先假设

* 对 $n\in A$ 足够大和任意 $t\ge0$，$\sum_{i=n}^{n+t}a_i b^{n-i}\ne0$。

例如，若从某处起 $|a_i|\le b-1$，这由首项严格支配有限余尾得到。下列常数允许依赖 $\alpha,b$、系数界和上述假设开始成立的位置。

对 $n\in A$ 足够大，若 $1\le g\le n$ 且 $(n-g,n)$ 内没有 $A$ 的点，则
$$
                  |A\cap[g,n+g]|\gg\log(2+g).                 \tag{3}
$$
尤其 $g$ 可以取为 $n$ 与前一个非零位置的距离。

写 $f(X)=aX^2+cX+d\in\mathbb Z[X]$ 为最小多项式，$\lambda=f'(\alpha)$，则 $\lambda^2=c^2-4ad$ 为非平方正整数。取
$$
 P=\sum_{i<n}a_i b^{-i},\qquad
 \beta=b^n(\alpha-P),\qquad \gamma=-b^n f(P).
$$
在真根处精确展开得
$$
                  \lambda\beta=\gamma+a b^{-n}\beta^2.        \tag{4}
$$
$\beta,\gamma$ 一致有界。将 $\beta$ 写为从位置 $n$ 开始的有符号展开，将 $\gamma$ 按 $P$ 和 $P^2$ 的各项直接展开，不作进位。$\gamma$ 的一次项和常数项都是整数，其所有负次幂只能来自
$$
 b^{-(i+j-n)},\qquad i,j\in A,\quad i,j\le n-g,\quad i+j>n.
$$
特别地，$i,j>g$。令 $H=A\cap[g,n+g]$，$k=|H|$。按相同负次幂合并后，每个系数绝对值为 $O(k)$，因为指定一端就决定另一端。

令 $t$ 为正整数且 $3t\le g$。在两份展开中各保留所有指数不小于 $-t$ 的项，所得 $\beta_t,\gamma_t$ 均在 $b^{-t}\mathbb Z$ 中。若下列两类距离都未落入 $(t,3t]$，
$$
 i-n\quad(i\in H),\qquad i+j-n\quad(i,j\in H),                \tag{5}
$$
则这两份展开在第 $t+1$ 至 $3t$ 位全空。尾和与 (4) 给出
$$
 |\lambda\beta_t-\gamma_t|\ll (1+k)b^{-3t}.
$$
当 $t\ge C\log(2+k)$，两截断均有界。又 $\beta_t\ne0$，故
$b^{2t}(\lambda^2\beta_t^2-\gamma_t^2)$ 是非零整数。由另一因子有界得
$|\lambda\beta_t-\gamma_t|\gg b^{-2t}$，取足够大的固定 $C$ 即矛盾。

因此对 $C\log(2+k)\le t\le g/3$ 的每个整数 $t$，(5) 至少一类有见证。它们都是
$$
                         \{n\}\cup H\cup(n-H)
$$
内的两点距离。若 $k\ge\log(2+g)$ 则 (3) 已得。否则上面的 $t$ 区间在 $g$ 充分大时含 $\gg\log g$ 个三的整数幂。由 (2) 得 (3)。有界 $g$ 时 $n\in H$ 即够。

## 从一个间隙到每个前缀

对充分大整数 $M$，记 $r=|A\cap[M,2M]|$。有
$$
                  |A\cap[M/(r+1),5M]|\gg\log M.                \tag{6}
$$
若 $r\ge\sqrt M$ 已成立。否则把 $[M,2M]$ 中的空位按连续段分成至多 $r+1$ 组，其中最大长度 $l$ 至少是 $(M+1-r)/(r+1)$。令 $n$ 为这个空段之后首个非零位置。因为 $\alpha$ 无理，这个位置存在。截断到该空段之前所得有理数 $P$ 的分母整除 $b^{2M}$，故由非零的 $f(P)$ 及其余因子有界，
$$
                    b^{-4M}\ll |\alpha-P|\ll b^{-n}.
$$
于是 $n\le4M+O(1)$。在 (3) 取 $g=\lceil M/(r+1)\rceil\le l+1$，它至少为常数乘 $\sqrt M$，并且 $n+g\le5M+O(1)$。可能多出的常数个位置删去即可得到 (6)。

对固定 $0<\theta<1$，取 $\theta'=(1+\theta)/2$。若 $A\cap[N^\theta,N]$ 已有 $(\log N)^2$ 个点，无须再证。否则对 $N^{\theta'}\le M\le N/5$，(6) 的整个窗口都在
$$
             [M/(1+(\log N)^2),5M]\subset[N^\theta,N].
$$
从 $\lceil N^{\theta'}\rceil$ 开始，每次把 $M$ 乘以 $\lceil10(1+(\log N)^2)\rceil$，可取 $\gg_\theta\log N/\log\log N$ 个互不相交的窗口。每个窗口至少付 $\gg_\theta\log N$ 个点。这就给出
$$
                |A\cap[N^\theta,N]|\gg_\theta
                    \frac{(\log N)^2}{\log\log N}.              \tag{7}
$$

现在取 $\alpha=(1-b^{-1})x$，$a_0=\lfloor x\rfloor$，$a_1=d_1-\lfloor x\rfloor$，$a_i=d_i-d_{i-1}$（$i\ge2$）。所有充分晚的非零起点都满足首项假设，因此 (7) 给出 (1)，指标移动一位只损失常数。特别地，在 $\sqrt2$ 的情形，推导保留了真正的二次方程，取 $f(X)=b^2 X^2-2(b-1)^2$ 即可，不要求多项式本原。

同样可对 $\alpha=(1-b^{-p})x$ 取任一固定 $p\ge1$，得到与前 $p$ 位所写数字不同的位置数也有 (7) 的下界。对[最近整数差分](endpoint-frobenius-phases.md)，其绝对值至多 $\lfloor(b+1)/2\rfloor\le b-1$，也有 (3)、(6) 和 (7)。这些推论没有要求纯端点尾或预定余数类。

## 证明的适用边界

(4) 的作用是把截断前缀的一对位置之和与一个真实尾部的单个位置放在同一距离表中。若直接数对，只有 $O(k^2)$ 的上界，损失一次平方根。对更高次方程，右边通常还会出现三个或更多位置之和，本页没有把同一结果外推到一般次数。式 (6) 的左端点依赖局部位置数，最后取不交窗口还损失了二重对数。以上是项目内推导，未作优先权判断。

## 加入定量子空间定理后的两层选点

沿用 (3) 的假设，可以进一步证明，对每个固定 $0<\theta<1$ 和所有充分大 $N$，
$$
 |A\cap[N^\theta,N]|\gg_\theta
 \frac{(\log N)^{9/4}}{(\log\log N)^2}.                      \tag{8}
$$
前面的相邻变化、固定步长变化和最近整数差分均适用。下面引入外部算术输入。关键是 (4) 中的 $\lambda$ 固定，所以排除的尺度对所有截断位置同时有效。

### 对所有截断统一的尺度

令 $L=\log N$，$\varepsilon=C_\theta\log L/\sqrt L$。只考虑 $T$ 为二的整数幂，$N^\theta\le T\le N$。除去
$$
                 O_{\lambda,b}(\varepsilon^{-2}\log^2(2/\varepsilon))
                                                                    \tag{9}
$$
个尺度后，对每个满足 (3) 假设、$4T\le g\le n\le N$ 的截断，至少有以下一项成立。

* $A$ 有点落在 $[n+\lfloor\varepsilon T\rfloor,n+3T]$。
* $[T,2T]$ 内的每段长度 $10\varepsilon T$ 的区间都含一个 $i+j-n$，其中 $i,j\in A$，$i,j\le n-g$。

事实上，若两项都失败，取整数 $T\le t\le2T$，使 $\gamma$ 在 $t$ 后连续 $\lfloor6\varepsilon T\rfloor$ 项为零。令 $h=\lfloor\varepsilon T\rfloor$，
$$
                    y=b^t\beta_h,\qquad p=b^t\gamma_t.
$$
二者均为整数，$y\ne0$ 且被 $b^{t-h}$ 整除。由 (4) 和两段空位，
$$
 b^{t-h}\le|y|\ll b^t,\qquad
 |\lambda y-p|\ll b^{t-3T}+N b^{-6\varepsilon T}+b^{t-n}
                 \le b^{-5\varepsilon T}
$$
（最后的不等式取充分大 $N$ 并吸收固定因子）。

应用[参数区间定理的二维形式](lag-ridout-annuli.md)，这里列明对应的固定权，免去额外分层。取 $\Psi=|y|$，实位两式 $y,p-\lambda y$ 的上界指数分别为 $1,-2\varepsilon$。每个素数 $\ell\mid b$ 处，$y,p$ 的上界指数分别取
$$
 -(1-3\varepsilon/2)v_\ell(b)\log_b\ell,\qquad 0 .
$$
这由 $t-h\ge(1-\varepsilon)t$、$\log_b\Psi=t+O(\varepsilon T+1)$ 且 $\log_b\Psi\le t+O(1)$ 得到。总指数为 $-\varepsilon/2$。为明确参数归一化，在实二次数域 $\mathbb Q(\lambda)$ 上取绝对乘积公式的归一绝对值。每个实嵌入处选对应的共轭形式，使评价后是原实式的绝对值的平方根。各实位按 $1/2$ 分摊上述实指数，各有限位按局部次数除以 2 分摊相应有理素数的指数。其余处用坐标、两指数皆零。记所得指数为 $e_{iv}$、均值为 $\bar e_v$，故 $\sum_v\bar e_v=-\varepsilon/4$。各处行列式绝对值为 1，所有形式的高度与种数均有固定上界。

直接取 $Q=\Psi^2$、$c_{iv}=(e_{iv}-\bar e_v)/2$，则每处权重和为零，$\sum_v\max_i c_{iv}=(2+\varepsilon/2)/4<1$。相应扭曲高度满足
$$
 \prod_v\max_i\bigl(\|L_{iv}(y,p)\|_v Q^{-c_{iv}}\bigr)
 \le\prod_v\Psi^{\bar e_v}
 =Q^{-\varepsilon/8}.
$$
故 [Evertse–Ferretti 定理 2.3](https://annals.math.princeton.edu/wp-content/uploads/annals-v177-n2-p04-p.pdf#page=10) 给出一个真例外子空间。其有理点至多落在一条有理直线上，因为两个有理向量若在有理数上独立，扩域后仍独立。线外除 $\log\Psi=O(1/\varepsilon)$ 的小高度外，$\log\Psi$ 落在 $O(\varepsilon^{-2}\log(2/\varepsilon))$ 个区间中，各区间端点比 $O(1/\varepsilon)$。因 $\log\Psi\asymp_b T$，每区间只涉及 $O(\log(2/\varepsilon))$ 个尺度，小高度已经不可能。同一直线上的 $p/y$ 固定，用最小分母绝对值 $y_0$ 得 $y_0^{-2}\ll|\lambda-p/y|\le1/|y|$，只多 $O(1)$ 个尺度。这就证明 (9)。选大 $C_\theta$，可将 (9) 压到 $L$ 的任意预先指定的小比例。

### 密集距离的代价

若 $k$ 个实点的距离在至少 $c_\theta L$ 个二倍尺度 $[T,2T]$ 上满足第二项的密集性（每长 $10\varepsilon T$ 都有距离），则
$$
             k\gg_\theta D,\qquad
             D=\frac{L}{\sqrt{\varepsilon\log(2/\varepsilon)}}.     \tag{10}
$$
把所有二倍尺度每连续 $B=\lceil\log_2(1/\varepsilon)\rceil$ 级分成一组。若一组的最小尺度为 $T_0$，就把排序后所有小于 $\varepsilon^2 T_0$ 的相邻间隔压成零，对整组使用这同一份压缩结果。被压掉总长度除以 $T_0$，再对组求和，按 (2) 的几何求和至多 $2\varepsilon^2 k$。压掉超过 $\varepsilon T_0$ 的坏组至多 $2\varepsilon k$ 个。若它们包含至少半数密集尺度，则 $k\gg_\theta L/(B\varepsilon)\gg D$。

否则至少半数密集尺度进入好组。好组内若有 $q$ 个密集尺度，在每个这样的 $[T,2T]$ 内压缩后仍需 $\gg1/\varepsilon$ 个不同距离，因为每个距离只改变了至多 $\varepsilon T_0$。只在 $[5T/4,7T/4]$ 取原距离即可保证不同尺度压缩后的距离也互异。每个都是原长度在 $[\varepsilon^2T_0,2^B T_0]$ 中的若干相邻间隔的和，在这些间隔的有序列表中连续，且不能跨越更大间隔。若组内这样的间隔有 $m$ 个，则和的种数至多 $(m+1)^2$。故 $q>0$ 时
$$
                   m\gg\sqrt{q/\varepsilon}\ge q/\sqrt{B\varepsilon}.
$$
每个间隔只参与 $O(1)$ 组，因为组首尺度的公比为 $2^B\ge1/\varepsilon$。对好组求和即得 (10)。

### 两层截断和互不相交的低位区间

令 $R=|A\cap[N^\theta,N]|$。设 $R\le L^{9/4}$，否则已得 (8)。置 $\delta=(1-\theta)/10$，用三段互相分开的尺度
$$
 I_j=[N^{\theta+j\delta},N^{\theta+(j+1)\delta}],\qquad j=7,4,1 .
$$
每段都有 $\gg_\theta L$ 个二的整数幂，且取 $C_\theta$ 足够大，去掉 (9) 后仍如此。

先选 $I_7$ 内一个二的幂 $Y$，使
$$
 G=A\cap[Y/(2L^3),6Y],\qquad |G|\ll_\theta R(\log L)/L.
$$
这是因为每个点最多对 $O(\log L)$ 个 $Y$ 计数。同 (6) 在 $[Y,2Y]$ 中最大空段后取首个非零位置 $n$，则 $Y\le n\le5Y$ 且可取 $g\ge Y/(2L^3)$。在 $I_4$ 上用 (9)。如果第二项在 $\gg_\theta L$ 个尺度成立，所需的两端 $i,j$ 均属于 $G$，对 $G\cup(n-G)$ 用 (10) 得 $|G|\gg_\theta D$，于是
$$
                         R\gg_\theta LD/\log L.                    \tag{11}
$$

否则第一项在 $\gg_\theta L$ 个尺度成立。可选至少 $\gg_\theta L/\log L$ 个偏移 $d$，满足
$$
 n+d\in G,\qquad N^{\theta+3.5\delta}\le d\le N^{\theta+5.5\delta},
$$
并且相继偏移比至少 $L^6$。确实，只取相隔至少 $\lceil10\log_2 L\rceil$ 个二倍级的那些尺度即可，因为 $\varepsilon>1/L$。各带 $[n+d/2,n+2d]$ 互不相交，记其中的点数为 $r_d$，则 $\sum r_d\le|G|$。

对每个这样的 $d$，在 $[n+d/2,n+d)$ 内取最大连续空段，再取其后首个非零位置 $n'$。由于 $n+d\in A$，
$$
 n+d/2\le n'\le n+d,\qquad g'\ge d/(4(r_d+1))\gg d/L^3 .
$$
这里 $g'$ 是 $n'$ 前的间隙。它远大于 $I_1$ 中所有尺度。在 $I_1$ 对此新截断再用 (9)。

* 若第一项在 $\gg_\theta L$ 个尺度成立，则 $r_d\gg_\theta L/\log L$，因为所取点仍在上述带内，每个点最多服务 $O(\log L)$ 个尺度。
* 若第二项在 $\gg_\theta L$ 个尺度成立，则
$$
 |G|+|J_d|\gg_\theta D,\qquad
 J_d=A\cap[d/(4(r_d+1)),2d].
$$
  为看清第二项的两端，只需考察 $i+j-n'\in[T,2T]$ 且 $i,j\in A$、$i,j\le n'-g'$。若 $i,j<n$，两者都至多 $n-g$，而和大于 $n$，所以两者都大于 $g$，都在 $G$。若某一端如 $i\ge n$，则 $i\in G$，另一端满足 $g'<j\le d+2T\le2d$，落在 $J_d$。这就能对 $G\cup J_d$ 连同绕 $n'/2$ 反射的一份应用 (10)。

若至少一半偏移属于第一种，求和得 $|G|\gg_\theta L^2/(\log L)^2\gg D$。否则至少一半属于第二种。此时或者 $|G|\gg_\theta D$，或者这些 $J_d$ 都至少含常数乘 $D$ 个点。因相继偏移比至少 $L^6$ 且 $r_d\le R$，这些低位区间全部互不相交，也全在 $[N^\theta,N]$ 内。故各种情形都有 (11)。代入 $\varepsilon$ 和 (10) 即得 (8)。

此处得到的仍是数位变化的下界。即使每次变化都满足这些估计，也还没有迫使变化时写出指定的 7。
