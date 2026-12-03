# 固定一个步长的标签斜率与端点返回

记 \(N=10^k,\ H=\lfloor\sqrt N\rfloor,\ r=\lfloor N^{1/10}\rfloor,\ R=H/r\)，\(R/2<q\le R\) 为一个固定素数，\(U_j=10^j-1\)。令 \(S=\lfloor N^{1/15}\rfloor,\ K=\lfloor N^{1/40}\rfloor\)。先用[模平方父表](prime-window-ramp-sieve.md)的输入：每个起点的各条边共用有理模板 \(z\)，\(10^iz\) 的既约分母 \(b\) 满足 \((b,10)=1\)、\(b\mid U_s^2\)、\(1\le s=s(b)\le S\)。每条行 \(E=i+qt\) 的整数 \(P\) 满足 \(|P-zQ|\le2/N,\ Q=10^E-10^i\)。令
\[
          \lambda=b/\gcd(b,U_s),\qquad
          \kappa=\lambda/\gcd(\lambda,q),\qquad
          \rho_E=U_s10^Ez .
\]
实际原父表的附加条件（短截距周期、原始时间块共同模板、真实完全既约内点与末端精度）与[时间和标签联合计数](prime-window-block-period-height.md)相同。以下所有组平均均指固定 \(q\) 的行数除以 \(r-1\)。

**逐步长结论。** 在实际原父表上，\(\kappa>K\) 的素数范数行对每个候选 \(q\) 的组平均均为
\[
                         O\left(\frac{N\log\log N}{k^3}\right).             \tag{1}
\]
这包括每个候选的全部 \(\lambda>qK\) 行，特别是原来的大分母分支。给定任意 \(\epsilon>0\)，除了预先由 \(k\) 决定的 \(O_\epsilon(k^{5+2\epsilon})\) 个候选以外，(1) 对每一个其余候选的全部 \(\lambda>K\) 行成立。此处要求的父表与短截距条件没有覆盖全部真实素数行。

**按实际斜率的固定幂节省。** 令
\[
     \Delta_K(y)=\min_{1\le d\le K}\|dy\|_{\mathbb R/\mathbb Z}.
\]
在仅有模平方条件的父表上，取固定 \(0<\theta<1/30\)。对 **每一个** 候选，满足 \(\Delta_K(q\rho_E)\ge N^{-1-\theta}\) 的行的组平均至多
\[
             O\left(N\left(\frac Sr+\frac1K+\frac{S N^\theta}{r}\right)\right).       \tag{2}
\]
此式计入合数范数，不限制 \(v=\operatorname{ord}_{\lambda}10\) 和 \(D_t=\lambda/\gcd(\lambda,U_{qt})\)。若取 \(\theta=1/100\)，右端为 \(O(N^{293/300})\)。特别地，在整个 \(K<\kappa\le N^{1+\theta}\) 区间结论 (2) 无条件成立：对每个 \(d\le K\)，非零距离 \(\|dq\rho_E\|\) 至少为 \(1/\kappa\)。由于 \(\kappa\mid 10^v-1\)，这也覆盖 \(K<\kappa\) 且 \(v\le (1+\theta)k\) 的每一行。当原父边还给
\[
          KqU_s\, |10^E(\sqrt2-z)|\le N^{-1-\theta},
\]
可以直接以真实端点条件 \(\Delta_K(q U_s10^E\sqrt2)\ge2N^{-1-\theta}\) 代入 (2)。前述逐标签分支中末端具有远超所需的精度。于是其余行必须在原数的实际端点满足一个高度 \(d\le K\) 的近整数关系。

### 一份短后继即可锁定全表

固定 \((i,q)\)，把标签按模 \(s\) 分表。各表去掉最后一行，再去掉与下一行相距 \(su\) 且 \(u>K\) 的第一行，每个源共至多 \(S+r/K\) 条。在每张仍有行的表只挑一对这样的短后继。设首端点 \(E\)，置 \(y=q\rho_E\)。由 \(b\mid U_s^2\) 和两个实际截距的差，存在整数 \(M\) 使 \(|uy-M|\le4/N\)。写 \(M/u=c/d\) 既约，故 \(d\mid u\le K\)。本表其它两标签相差 \(sw\) 时，同样有 \(|wy-m_w|\le4/N\)。这是因为本表不同端点的 \(\rho_E\) 之差为整数，\(\lambda\mid U_s\)；改变端点时整数见证随之平移。

交叉相乘得 \(|w M-u m_w|\le4(w+u)/N<1\)，故 \(dm_w=wc\)，因而 \(d\mid w\)。令 \(t_0\) 为本表原始最小标签，\(E_0=i+qt_0\)。在 \(y_0=q\rho_{E_0}\) 处把 \(c/d\) 相应平移一个整数。则表内全部标签为 \(t_0+sdn\)。\(y_0\) 的既约分母恰为 \(\kappa\)，因此有整数
\[
          e'=\kappa(c-d y_0),\qquad |e'|\le 4\kappa d/(Nu)\le4\kappa/N .
\]
若 \(\kappa>K\)，必有 \(e'\ne0\)，从而 \(\kappa\ge N/4\)。若 \(K<\kappa<N/4\)，任一非空表都没有短后继，已由首轮删行全部计完。

在最小标签处记 \(a/b=10^{E_0}z\)，\(P_*\) 为整数分子，\(T=10^{qsd}\)。全表仍有整数延拓
\[
    Q_n=10^i(10^{qt_0}T^n-1),\qquad
    P_n=P_*+(a/b)(T^n-1)+(e'/\kappa)n,
\]
因为 \(P_n-P_*=cn+(a/b)(T^n-1-qdnU_s)\)，末项的括号被 \(b\) 整除。每个表现在只需要它自身的一份实际短后继，对两个不同候选在同一物理端点相遇没有要求。

真实截距在最小、最大标签间沿直线变化。若该跨度的归一化长度为 \(n_{\max}\)，则
\[
       n_{\max}\,\Delta_K(y_0)\le n_{\max}|c-dy_0|\le4/N .
\]
本表所有端点有相同的 \(\Delta_K(y_0)\)。因此满足 (2) 的表只有 \(1+4N^\theta\) 个可能指标；加首轮删行即得 (2)。转到 \(\sqrt2\) 的陈述使用 \(\Delta_K\) 的 Lipschitz 常数至多 \(K\)。

### 两标签的整数约束只消耗一次固定素数

沿用原父表的输入，取规范的 \(s\)，并令 \(h_t\le r\) 为真实截距的周期。有 \(\lambda\mid\operatorname{ord}_b10=s\lambda\)，由 \(b\mid U_{qt}U_{h_t}\) 的[乘积阶提升](prime-window-ramp-factors.md)有
\[
           \lambda\mid q C_t U_{t},\qquad C_t=[t,h_t]\le r^2 .
\]
时块内不同源上曾有过的两真实标签 \(t,t'\) 可使用这个相同 \(\lambda\)。将第一式乘 \(C_{t'}\)、第二式乘 \(C_t\)，再取最大公因数，得到
\[
       \lambda\mid q C_t C_{t'} U_{(t,t')},\qquad q C_t C_{t'}\le q r^4\ll N^{4/5}.
\]
又 \(\lambda\mid U_s\)，所以 \(\lambda\mid q C_t C_{t'}U_{(s,t,t')}\)，方法是另将 \(U_s\) 也乘同一系数再取最大公因数。这些结论允许 \(q\mid\lambda\)。由于非零斜坡要求 \(\lambda\ge\kappa\ge N/4\)，整个块的非空模 \(s\) 标签类的代表两两具有 \(\gg\log\lambda\) 的公因子。Green–Walker 定理按二进段应用，类数为 \(O(s/\log\lambda)\)。所有这些类延拓后合计至多有 \(O(r/\log\lambda)\) 种标签。[Green–Walker 定理 1.1](https://doi.org/10.1017/S0963548321000092)

### 时间费用与例外候选

取 \(\log\lambda\ge k^2\) 的块，单用这些标签与每标签 \(k\) 的真实起点间距即得组平均 \(O(N/k^3)\)。对剩余非零斜坡，\(\log(2+|e'|)\ll k^2\)。[逐表素数筛](prime-window-ramp-factors.md)和[加权阶估计](prime-window-order-sieve.md)仅需线性项分子非零且其对数为 \(O(k^2)\)；筛去整除 \(10b e'\) 的素数即可。因此任意实际两端之间长 \(X\ge N^{1/100}\) 的表至多贡献 \(O(X\log\log N/k)\) 条真素数行。其余表每源至多 \(S N^{1/100}\) 项，已是固定幂节省。

用[时间块填充](prime-window-block-period-height.md)在每张长表中至少取固定比例的延拓项：这些项有同实际末端相同的分子模 10 剩余和至多 \(5/N\) 的真实误差。固定标签时起点仍相距至少 \(k-1\)。因此每个 \(q\) 的 \(\sum X\ll Nr/k^2\)，乘入素数筛并按 \(r-1\) 归一化给 (1)。首轮的 \(S+r/K\) 以及 \(i=0\) 的费用都被吸收。此处没有任何跨候选的剩余行费用。

最后，如果 \(K<\lambda\) 而 \(\kappa\le K\)，则 \(q\mid\lambda\)，故 \(\operatorname{ord}_q10\mid v=\operatorname{ord}_{\lambda}10\)。若 \(\operatorname{ord}_q10\ge k^{3+\epsilon}\)，[逐组高阶估计 (5)](prime-window-block-period-height.md)给本分支组平均 \(O(N k^{-3-\epsilon/2})\)，因为 \(\tau(v)=v^{o(1)}\)。每个余下候选整除 \(\prod_{j\le k^{3+\epsilon}} U_j\)，其十进对数为 \(O(k^{6+2\epsilon})\)，而 \(\log_{10}q\gg k\)，故例外素数至多 \(O_\epsilon(k^{5+2\epsilon})\) 个。

[Lean 算术核验](Formal/DecimalBlocks/PrimeWindowSingleStrideRamp.lean)包括固定步长的一份近似锁定所有标签、既约分母下界、整数斜坡延拓、两标签共用一次素步长，以及非零斜率对整表宽度的限制。Selberg 筛和时块计数在上面逐步长应用。
