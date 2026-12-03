# 从已读整数向前筛选无 7 词的分支

令 $\alpha=\sqrt2,\ \beta=1/\sqrt2$。给定任意非负整数 $P$ 作起点，每步任选一个非 7 数字 $d$，写 $P'=10P+d$。固定 $h\ge0$，此次候选通过的条件是
$$
       \{-\beta P'\}\in\beta K_h,\qquad
       K_h=\bigcup_{v\in A_h}[v/10^h,(v+1)/10^h),
$$
其中 $A_h$ 是全部无 7 的 $h$ 位词，含前导零，$K_0=[0,1)$。如此逐位检查，无须先写入将来的 $h$ 位。若 $P$ 是 $\lfloor10^j\sqrt2\rfloor$，此条件是从第 $j+1$ 位起的真实尾无 7 的必要条件。对于任意整数锚，相同的分支界均成立。

严格说，$P=\lfloor k\alpha\rfloor$、$u=k\alpha-P\in[0,1)$ 时，有 $\{-P/\alpha\}=u/\alpha$。因此对子前缀作上述检验，等于检查它是否形如 $\lfloor k\alpha\rfloor$ 且对应的真实余数前 $h$ 位没有 7；在整数运算中只需试 $k=\lceil\beta P'\rceil$。这个恒等式对任意 $\alpha>1$ 成立。这里 $\sqrt2$ 决定了不同子字的精确相位间距和以下整数常数。

## 任意位置的出度

设 $z=\{-10\beta P\}$，选 $d$ 后的余数相位为 $y=\{z-\beta d\}$，下一轮输入相位为 $\{10y\}$。对 $h=0$，允许的 $d$ 是 $[0,9]$ 内形如 $\lfloor\alpha(z+k)\rfloor$ 的整数，另剔除 7。满足范围的整数 $k$ 组成一个连续段，且 $8\sqrt2>10$，故至多八个。若达到八个，写 $u=\alpha(z+k_{\min})\ge0$，则 $u+7\sqrt2<10$；第六项满足 $7< u+5\sqrt2<10-2\sqrt2<8$。所以八个子字中必含 7，删去后至多七个。这个一步上界对任意更长的预检也成立。

跨步后还可减少分支。例如预检四位时，对任意锚最多有 **187 条连续三步都通过的路径**。对长度 $3s+r$、$0\le r<3$，可接受词数至多 $187^s7^r$。其余数值列在表中，区间是全圆周相位的精确最小、最大值。每个平台右连续，任一取值都出现在非空区间；$\{-10\beta P\}$ 随非负整数 $P$ 稠密，故表中两端均可由某个整数锚达到。

| 预检位数 $h$ | 一步路径数 | 两步路径数 | 三步路径数 |
|---:|---:|---:|---:|
| 0 | 6–7 | 36–47 | 224–303 |
| 1 | 4–7 | 22–44 | 124–261 |
| 2 | 3–7 | 15–43 | 75–238 |
| 3 | 2–7 | 8–40 | 36–207 |
| 4 | 1–7 | 2–39 | 5–187 |
| 5 | 0–7 | | |

当 $h=5$，闭区间 $[339069,339070]/10^6$ 内所有输入相位的一步出度均为零。故如果真实前缀 $P_j$ 的 $\{-10\beta P_j\}$ 落在此区间，第 $j+1$ 到 $j+6$ 位内必有 7。这给出前向的单区间充分条件。对整数平方根逐支复算还给出两个零出度的真实锚：$j=111697,133583$ 时随后的六位分别为 `799858`、`031437`。它们落在零出度集合的其他分量。该集合是否被真实相位无穷次访问仍然未知。

## 有限复算

从 $C_0(z)=1$ 开始，逐步计算
$$
 C_{s+1}(z)=\sum_{d\ne7}
  \mathbf1_{\beta K_h}(\{z-\beta d\})\,C_s(\{10(z-\beta d)\}).
$$
各 $C_s$ 均为有限阶梯函数。把上一步的分段端点 $v$ 拉回为 $(v+j)/10$， $0\le j<10$；与 $\beta K_h$ 的端点合并，求两函数之积，再对九个平移逐个叠加跳量。零点处沿圆周回绕。每个端点都是 $(a+b/\sqrt2)/D$，$a,b,D$ 为整数，排序用整数平方根计算精确下整部，必要时提高精度直到不同点分离。相同端点先合并跳量，区间取左闭右开。程序还对连续 80 个整数锚用整数平方根逐路径递归，逐个比较它们的路径数。

这个树只要求各行自己预测到的 $h$ 位避 7，允许它预测的数字与后来实际选择的候选数字不相同。若还要求每一步遵循上一步预测的**确定**下一位，给定一个有效 $P$ 已唯一确定 $k=\lceil P/\sqrt2\rceil$ 和余数 $k\sqrt2-P$，此时自然只有一条继续。项目先前从后一段的两个平方差反推前缀，并有以有理 Newton 修正量近似随后词的正向判据。这里统一于所有整数锚的量是独立逐行筛的分支数。真实数的远起点可以对应不同锚，表中数字不能用于上界其全词库或断定真实某个位频率。[后块反推](doubled-prefix-backward-sieve.md) · [有理前向预测](doubled-prefix-rational-orbit.md)

此外，同尾有理平移 $x'=\sqrt2+a/10^L$ 并不带来新的逐位范数。对 $j\ge L$，$\lfloor10^j x'\rfloor-10^j x'=\lfloor10^j\sqrt2\rfloor-10^j\sqrt2$ 在二次数域中逐点相等，故它们的共轭和范数也相等。

Lean 形式化了互反余数恒等式、指定乘数剩余类的相位恒等式、八项中必含 7 的取整以及八步超出十宽的实数界。有限阶梯的完整极值和零出度闭区间使用独立的整数脚本核算。复算三步四位的 187 界采用 `python3 beatty_prefix_branching.py --extended`。[Lean 模块](Formal/DecimalBlocks/BeattyPrefixBranches.lean) · [精确计数](beatty_prefix_branching.py)

## 只在一个长块末端检查，能筛掉多少个词？

上面的三步计数需要逐行检查。若先放行整块的前 $n-1$ 个位置，只在最后一个位置预检 $h=\lfloor0.84\log_{10}n\rfloor$ 个未来位，则对任意已写整数 $P$，存活者也至多 $O(9^n n^{-0.038})$。这个界使用 $1/\sqrt2$ 的丢番图性质。下面的推导还适用于其他固定进制。

在 $A_n$ 上均匀选 $m$，相位 $\{-\beta(10^nP+m)\}$ 的频率 $l\ge1$ 的 Fourier 系数，其模恰为
$$
 \prod_{j=0}^{n-1}|\Phi(10^j l\beta)|,\qquad
 \Phi(t)=\tfrac19\sum_{d\ne7}e^{2\pi i dt}.
$$
若 $\|t\|\ge1/12$，几何和给 $|\Phi(t)|\le(1+1/\sin(\pi/12))/9<0.55$。在一段 $s\le j\le t$ 均满足 $\|10^jl\beta\|<1/12$ 时，将各相位取成有符号最近剩余，相邻两项严格相差十倍，因为两个候选相差的整数绝对值小于 $11/12$。另一方面 $|m^2-2k^2|\ge1$（$m\ge1$、$k$ 取最接近 $m/\sqrt2$ 的整数）给 $\|m\beta\|\ge1/(4m)$。故 $t\le2s+\log_{10}l+O(1)$。对这些连续段依次应用端点界，包括首尾残段，就得到至少 $\log_2(n/(1+\log l))-O(1)$ 个收缩因子。所有起始平移 $10^nP$ 的影响都只是模为一的系数。

写 $c=\log_2(1/0.55)>0.86$。对 $l\le n$，上述系数模至多 $O(((1+\log n)/n)^c)$。Erdős–Turán 差异度不等式求和至 $n$，给出弧上的归一误差 $D_n\ll n^{-1}+n^{-c}(1+\log n)^{1+c}\ll n^{-0.85}$。接受区域是总长 $\beta(9/10)^h$ 的 $9^h$ 个不交半开区间，故存活比例为 $\beta(9/10)^h+O(9^h D_n)=\beta(9/10)^h(1+O(n^{-0.01}))\ll n^{-0.038}$。相对误差用到 $10^h D_n\ll n^{-0.01}$，对所有整数锚一致。[Erdős–Turán 原文](https://users.renyi.hu/~p_erdos/1948-03.pdf)

一般地，固定整数进制 $B$、字母集 $A\subsetneq\{0,\ldots,B-1\}$ 且 $|A|\ge2$，以及任意固定实二次无理数 $\alpha>1$。令 $g=\gcd\{d-\min A:d\in A\}$，将字母先减 $\min A$ 再除 $g$，归一化后所有字母差的最大公因数为一。其指数平均的模只有在整点才可能为一，在 $\|t\|\ge 1/(B+2)$ 上有某个一致上界 $\rho_{B,A}<1$。对 $B^jgl/\alpha$ 应用相邻乘 $B$ 和二次无理数的 $\|m/\alpha\|\gg_\alpha1/m$，同样得到 $D_n\ll_{\alpha,B,A} n^{-c_1}$，其中可取任意 $0<c_1<\min(1,\log_2(1/\rho_{B,A}))$。选 $h=\lfloor (c_1/2)\log_B n\rfloor$，接受区域总长 $\alpha^{-1}(|A|/B)^h$、区间数至多 $|A|^h$，故仅一次检查就可将 $|A|^n$ 个候选压至 $O_{\alpha,B,A}(|A|^n n^{-\epsilon})$，某个 $\epsilon=\epsilon(B,A)>0$。更精确地，存活比例为 $\alpha^{-1}(|A|/B)^h(1+O_{\alpha,B,A}(n^{-c_1/2}))$，因为区间误差与主项的比值至多 $O_{\alpha}(B^hD_n)$。进制和字母表均先固定，未要求同一个 $\sqrt2$ 在不同进制的实际数位相互独立。

同一误差指数适用于任意固定实代数无理数 $\alpha>1$。Roth 定理给每个 $\eta>0$ 以 $\|m/\alpha\|\gg_{\alpha,\eta}m^{-1-\eta}$。坏段端点因而满足 $t\le(2+\eta)s+(1+\eta)\log_B(gl)+O_{\alpha,B,\eta}(1)$，上面的指数底 $2$ 改为 $2+\eta$。对任意严格低于 $\log_2(1/\rho_{B,A})$ 的目标指数都可先取充分小的 $\eta$。十进制只禁 7 时取 $\eta=0.01$，则 $\log_{2.01}(1/0.55)>0.85$，仍给 $n^{-0.01}$ 的相对误差和 $n^{-0.038}$ 的存活比例上界。一般代数数的隐常数由 Roth 定理给出，不能由此得到可计算的统一起始尺度。二次无理数的证明只用范数。[Roth 定理原文](https://doi.org/10.1112/S0025579300000644)

**一个 Liouville 斜率的反例。** 固定 $B,A$ 如上和任意 $\theta>0$，写 $h=\lfloor\theta\log_B n\rfloor$。取 $s_1=2,\ s_{j+1}=B^{js_j}$，$\beta=\sum_{j\ge1}B^{-s_j}\in(0,1)$、$\alpha=1/\beta$。分母 $q=B^{s_j}$ 的截断与 $\beta$ 相差至多 $2B^{-s_{j+1}}$；这些有理逼近表明 $\beta$ 为 Liouville 数。令 $n=\lfloor s_{j+1}/2\rfloor$，则对**所有** $0\le m<B^n$，$\beta m$ 均在 $q^{-1}\mathbb Z$ 的 $\delta=2B^{-n}$ 邻域。使这一网格的任一圆周点在平移后接近 $\beta K_h$ 至多 $\delta$ 的平移集合，其长度至多
$$
 q\big[\beta(|A|/B)^h+2|A|^h\delta\big]=o(1).
$$
首项取对数后来自 $s_j\log B-\theta(1-\log_B|A|)\log n\to-\infty$。用闭柱作同样的长度上界，补集含开区间。整数锚给出的平移 $\{-\beta B^nP\}$ 稠密，故在每个充分大的这类 $n$ 上都有真正整数锚，使全部 $|A|^n$ 个续词均失败。这个反例针对随尺度与锚一致的相对主项；它没有指定该锚就是 $\alpha$ 自身的真前缀。

## 利用分母的有限素数因子把预检推到超对数长度

固定上述 $B,A$，$\alpha>1$ 为任意实代数无理数，$\beta=1/\alpha$，写
$$ S(n)=(\log n)^{3/2}/\sqrt{\log\log n}.$$
在充分大的 $n$，$A_n$ 的整块旋转相位差异度满足 $D_n\ll\exp(-c S(n))$，某个 $c>0$ 只依赖固定数据。因此只查末端时，所有 $h\le c S(n)/(2\log B)$ 都有一致的存活比例
$$
 \alpha^{-1}(|A|/B)^h\bigl(1+O_{\alpha,B,A}(e^{-cS(n)/2})\bigr). 
$$
特别是 $h=\lfloor(\log n)^{1+\delta}\rfloor$、任意固定 $0<\delta<1/2$ 均适用。每个给定的初始锚取遍所有 $|A|^n$ 个候选。没有对单条真实十幂轨道的命中概率作抽样假设。

下面直接对固定 $\beta$ 用 Bugeaud–Evertse 推论 5.2，允许 Fourier 频率随 $n$ 增长。取 $1\le l\le\exp(n^{1/4})$，令 $k=gl$，只看整数 $\lceil\sqrt n\rceil\le j<n$。把 $\|k B^j\beta\|<1/(B+2)$ 的相连下标划成极大段 $[s,s+L)$，包括可能被窗口截断的两端。段内的有符号最近余数严格逐步乘 $B$，故 $p$ 取最接近 $y\beta$ 的整数、$y=kB^s$ 时
$$ |\beta-p/y|\le B^{-L}/y. $$
这里因末步最近余数小于 $1/(B+2)$，反推 $L-1$ 步给出的因子为 $B/(B+2)<1$。对固定 $l$，两段若给同一条有理线 $p/y=p'/y'$，较晚的初始余数便等于较早余数乘以相应的 $B$ 幂。所有中间放大值的绝对值均不超过较晚值，这些值也都是中间时刻的最近余数，故中间每行都在同一段。于是不同段的有理线彼此不同。

置 $u_0=C\sqrt{\log\log n/\log n}$，其中固定的 $C$ 稍后选大。对任意 $u_0\le u\le1$、满足 $L\ge us$ 的段，$\log_B k\le us/8$ 对整批频率成立。因而 $y\le B^{s(1+u/8)}$，实处有 $|\beta-p/y|\le y^{-1-u/2}$。有限处用所有素数 $v\mid B$，取 $\theta_v=\log_B(v^{\operatorname{ord}_v(B)})$，则 $|y|_v\le B^{-s\theta_v}\le y^{-(1-u/8)\theta_v}$。实处和有限处的指数之和是 $2+3u/8$。$y\ge B^{\sqrt n}$ 足以满足推论所需的 $y>\max(2H(\beta),2^{4/(3u/8)})$。该推论允许未约分的 $(p,y)$；其有理线数上界，加上刚证的单射性，给
$$ \#\{[s,s+L):L/s\ge u\}\ll_{\deg\beta} u^{-3}\log(2/u). $$
借助固定代数数的 Liouville 下界 $\|m\beta\|\gg_\beta m^{1-\deg\beta}$，每段的 $L/s\ll_{\beta,B}1$ 在当前尺度与频率范围内一致。因此 $u>1$ 的层只贡献 $O_{\beta,B}(1)$ 的总对数长度。[Bugeaud–Evertse 推论 5.2，印刷页 229](https://www.impan.pl/shop/en/publication/transaction/download/product/83574#page=9) · [分段计数在固定稀疏周期片段上的应用](unbounded-gap-ridout-count.md)

每段占用 $\log(1+L/s)$ 的对数长度。对于 $L/s\ge u_0$ 的长段，利用 $\log(1+x)\le x$ 并对上界作层积分，总长至多 $O_{\beta,B}(1)+O(u_0^{-2}\log(2/u_0))$。选择固定的充分大 $C$，此量在所有充分大的 $n$ 上至多 $(\log n)/4$。整窗的对数长度为 $(\log n)/2+o(1)$。设 $G$ 为其中 $\|kB^j\beta\|\ge1/(B+2)$ 的下标数，短段至多 $G+1$ 个、每段对数长度小于 $u_0$；另外 $G$ 个单独下标各占至多 $1/\sqrt n$。因此 $G\gg(\log n)/u_0\gg S(n)$。每个这样的因子都给前节的固定收缩 $\rho_{B,A}<1$，统一得到系数模 $\ll\exp(-c' S(n))$。Erdős–Turán 求至 $\lfloor\exp(n^{1/4})\rfloor$，调和和的因子 $O(n^{1/4})$ 可由指数吸收，得上述差异度界。相对误差再次由 $O_\alpha(B^h D_n)$ 给出。

## 同时规定小数点后的整个词和乘数剩余类

同一估计控制**每一个**目标词。给定任意非负整数锚 $P$、任意 $h$ 位 $B$ 进词 $w$（可含禁字、重复禁字以及前导零），任意正整数模数 $Q$ 和剩余类 $a\bmod Q$。候选仍为 $P'=B^nP+m,\ m\in A_n$。计数满足以下条件的候选：$P'=\lfloor k\alpha\rfloor$、$k\equiv a\pmod Q$，且 $k\alpha$ 的小数前 $h$ 位正好为 $w$。对每一个候选至多有一个这样的非负整数 $k=\lceil P'/\alpha\rceil$。写 $I_w=[w/B^h,(w+1)/B^h)$，存在这样的 $k$ 当且仅当
$$
        \{-\beta P'/Q\}\ \in\ (\beta I_w-a)/Q\pmod1.
$$
因为这等价于存在 $u\in I_w$ 使 $\beta(P'+u)\in a+Q\mathbb Z$。这个圆弧长 $1/(\alpha Q B^h)$。

对于所有 $1\le Q\le\exp(n^{1/4})$，上一节的差异度界同样适用于 $\beta/Q$，常数统一。确切地说，段首 $s$ 仍取 $y=glB^s$，令 $p$ 为最接近 $y\beta/Q$ 的整数。现在给固定 $\beta$ 的逼近是 $Qp/y$，且 $|\beta-Qp/y|\le Q B^{-L}/y$。在 $L\ge us$ 时 $\log_B Q\le us/8$，因而 $Q B^{-L}\le B^{-7us/8}\le y^{-u/2}$。有限处作用在 $y$ 上，完全保留；对固定 $l,Q$ 两段若落在同一条有理线，就有 $p/y=p'/y'$，两段仍合并。Liouville 粗界变成 $\|y\beta/Q\|\gg_\beta y^{1-\deg\beta}/Q$，足以保持 $L/s\ll_{\beta,B}1$。这逐项验证了统一差异度所需的三个修改。

因此有常数 $c=c_{\alpha,B,A}>0$，令 $n$ 充分大，只要 $\log Q+h\log B\le cS(n)/2$，所求项数就是
$$
 \frac{|A|^n}{\alpha Q B^h}\bigl(1+O_{\alpha,B,A}(e^{-cS(n)/2})\bigr). \tag{1}
$$
锚、模数、剩余类、目标词和词长可在这个范围内随 $n$ 同时改变。任意非空的 $h$ 位词族 $\mathcal W$ 也适用，右边乘 $|\mathcal W|$；每个词的相对误差均有同一上界。取十进、$Q=10^r$、$a=0$，可要求 $k$ 至少以 $r$ 个零结尾，同时在 $k\alpha$ 的小数点后指定 $h$ 个 7，此时 $r+h$ 共享上面的尺度预算。$P'$ 变化时乘数 $k$ 也变化。固定的 $\sqrt2$ 展开需要 $k=10^j$；仅知道 $10^r\mid k$ 不能把所计数的众多 $k$ 限定为十的纯幂。

数学文献中，Drmota–Mauduit 研究了数位受限整数的 Weyl 和，包含缺字的情形；Beatty 集的区间判据也用于其他被计数的整数族。本文的具体组合是固定代数旋转、增长的预检词长与乘数模数，以及同一误差对每个初始锚成立。此处不主张文献首创。[Drmota–Mauduit，特别见缺字讨论](https://dmg.tuwien.ac.at/drmota/drmota-mauduit-aif.pdf#page=25) · [Beatty 集的区间判据](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/F83D838ECBFECD39AFD91172D1469AB5/S0004972708000853a.pdf)

## 多个斜率共享同一个整数部分

固定 $t$ 个实代数数 $\alpha_i>1$，假设 $1,1/\alpha_1,\ldots,1/\alpha_t$ 在 $\mathbb Q$ 上线性无关。整数部分都取同一个 $P'=B^nP+m$，在第 $i$ 个坐标要求 $P'=\lfloor k_i\alpha_i\rfloor$、$k_i\equiv a_i\pmod{Q_i}$，以及 $k_i\alpha_i$ 在固定进制 $B_i$ 的小数前 $h_i$ 位等于预定词 $w_i$。写 $S=S(n)$，则存在固定的 $c>0$，当 $\sum_i(\log Q_i+h_i\log B_i)\le cS/2$ 时，计数为
$$
 |A|^n\prod_{i=1}^t\frac1{\alpha_i Q_i B_i^{h_i}}\,
       (1+O(e^{-cS/2})).
$$
例如同一个十进制无 7 的整数可同时为 $\lfloor k_1\sqrt2\rfloor$ 和 $\lfloor k_2\sqrt3\rfloor$，分别规定二进、十进的目标词。这里每个根有自己的 $k_i$；同一斜率重复输入不满足有理线性无关条件。

证明观察 $\{-P'/(Q_i\alpha_i)\}_{i=1}^t$ 的联合差异度。取非零整频率向量 $\mathbf l$、$\|\mathbf l\|_\infty\le H=\exp(n^{1/4})$。线性独立给 $\xi=\sum_i gl_i/(Q_i\alpha_i)\notin\mathbb Q$。所有 $\xi$ 都在一个固定次数的数域内；高度的和、积不等式给 $\log H(\xi)=O(n^{1/4})$，因为所有 $Q_i\le H$、维数固定。对 $\|B^j\xi\|$ 直接作同一坏段分解，这次取 $y=B^s$。实处实为 $|\xi-p/y|\le B^{-L}/y$，当 $L\ge us$ 时可取 $f_\infty=1+u$，有限处取 $f_v=\log_B(v^{\operatorname{ord}_v(B)})$。$s\ge\sqrt n$ 使 $B^s>2H(\xi)$ 一致成立；推论 5.2 的有理线数只依次数和 $u$。相同有理线仍合并两段。固定次数的 Liouville 不等式给 $\|y\xi\|\ge e^{-O(n^{1/4})} y^{1-D}$，其中 $D$ 可取固定数域的次数；这是把 $H(\xi)$ 和最近整数 $|p|\le y e^{O(n^{1/4})}$ 代入有理逼近高度下界的结果。因此 $L/s$ 一致有界，层积分给指数和 $\ll e^{-c'S}$。多维 Erdős–Turán–Koksma 不等式的 Fourier 权总和 $O_t((1+\log H)^t)$ 仍可吸收，故对每个目标矩形的绝对误差至多 $O(e^{-c S})$，与体积比较即得所述相对误差。[多维差异度不等式，定理 3.26](https://web.maths.unsw.edu.au/~josefdick/preprints/DP_book_preprint.pdf#page=84)

还可固定同一个 $k$，为 $k\sqrt2$ 与 $k\sqrt3$ 同时指定长词，并在读过部分整数数位后继续计数。[同一乘数的多坐标定理](joint-beatty-words.md)
