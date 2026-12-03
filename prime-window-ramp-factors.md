# 非零斜率的实际素数筛与截距周期共因子

沿用[真实父行和有理斜坡](prime-window-ramp-sieve.md)的记号。写 \(N=10^k\)，\(r=\lfloor N^{1/10}\rfloor\)，\(H=\lfloor\sqrt N\rfloor\)，\(R=H/r\)，\(R/2<q\le R\) 为候选素数，\(U_s=10^s-1\)。同一物理顶点共用一个有理模板。每条原行有整数 \(P\)、分母 \(Q=10^i U_{qt}\)、模板 \(z\)，且 \(|P-zQ|\le2/N\)。源相位 \(10^i z\) 的既约分母 \(b\) 与 10 互素，\(b\mid U_s^2\)，\(s=s(b)\le S=N^{1/15}\)，\(\lambda=b/\gcd(b,U_s)\)。

**逐起点一致的素数筛。** 取 \(K=\lfloor N^{1/40}\rfloor\)，任取 \(P_0\ge1\) 个候选。只计 \(K<\lambda\)、有真实截距周期 \(h\le r<q\) 使 \(b\mid U_{qt}U_h\)、且 \(|P^2-2Q^2|\) 为素数的真实内点行。这里 \(s\) 采用[规范半分母阶](prime-window-lagwise-templates.md)，故普通周期为 \(s\lambda\)。其组平均再对给定候选平均满足
\[
              O\!\left(\frac{N\log\log N}{k^2}+\frac N{P_0}\right).             \tag{1}
\]
提升分母可以任意大，适用假设只要求顶点模板一致。在 \(\lambda\ge NR/16\) 的部分，固定 \((i,q)\) 实际可用的模 \(s\) 余数类至多 \(O(s/\log\lambda)\)。因此，单看 \(\log\lambda\ge N^\gamma\) 的源，每个候选（甚至计合数范数）都有 \(O(N^{1-\gamma})\) 的组平均。对于较小的提升，真素数在单张有非零斜率的表中只占 \(O((\log\log N)/k)\) 的可用位置，两种节省可相乘。这里的全表指具备上述模板与截距的行；固定 \(\sqrt2\) 全部真素数行的无穷尺度幂节省仍然开放。

[跨时间的原父行估计](prime-window-block-period-height.md)使用一整段时间共用的模板，并计入固定标签的起点间距。单张延拓中真素数所占比例与上面的逐源计数仍可单独使用。[原表的通用间距](prime-window-periodic-gaps.md)

### 从碰撞到一条处处为整数的斜坡

固定 \((i,q)\)，按 \(t\bmod s\) 分表，去掉每表最后一行及下一标签差 \(sv\) 中 \(v>K\) 的第一行，每个源的费用不超过 \(S+r/K\)。给剩余第一行记物理终点 \(E\)。若同一个 \(E\) 有两个不同候选的剩余行，前述文献中两次交叉相乘已给出如下结论。同一张原表中所有标签差都是 \(sd\) 的倍数，其中 \(d\mid v\)，\(1\le d\le K\)。对该表最小标签 \(t_0\)，写 \(E_0=i+qt_0\)，\(a/b=10^{E_0}z\) 为既约相位，\(\rho=U_s a/b\)。所有终点的相位 \(U_s10^Ez\) 模一相同；给共同的有理逼近加相应的整数后，在 \(E_0\) 处可记成 \(c/d\)。令
\[
    e=\lambda(c-d\rho)\in\mathbb Z,
    \qquad 0<|e|\le 4\lambda/(Nq).
\]
整数非零来自 \(\operatorname{den}(\rho)=\lambda>K\ge d\)。具体地，由短后继有 \(|\rho-c/d|\le4/(Nqv)\)。从 \(t_0\) 到任一标签 \(t_0+sdn\) 的有理分离，则将对应截距的差确定为 \(qn(c-d\rho)\)。

置 \(T=10^{qsd}\)。整张原表的行都属于显式序列
\[
 Q_n=10^i(10^{qt_0}T^n-1),\qquad
 P_n=P_\ast+\frac{a}{b}(T^n-1)+\frac{qe}{\lambda}\,n .                 \tag{2}
\]
这里 \(P_\ast\) 是最小标签的整数分子。对未出现在原表中的任意 \(n\ge0\)，(2) 也给出整数，因为
\[
 P_n-P_\ast=qcn+\frac ab\big((1+U_s)^{qdn}-1-qdn U_s\big),
\]
括号内为 \(U_s^2\) 的倍数。以下只把延拓用于计数上界。

### 非零乘数使所有分裂素数都可检验

令 \(I\) 为任意连续 \(X\) 个非负整数。取分裂素数 \(\ell\equiv1,7\pmod8\)，\(\ell\nmid10bqe\)。固定其中一个平方根 \(y_\ell^2=2\bmod\ell\)，令 \(L_\ell=\operatorname{ord}_\ell T\)。在每个固定的 \(n\bmod L_\ell\) 类内，\(Q_n\) 模 \(\ell\) 为常数，\(P_n\) 模 \(\ell\) 对 \(n\bmod\ell\) 是非零斜率的仿射式。因此条件 \(P_n=y_\ell Q_n\bmod\ell\) 恰好占一个模 \(\ell\) 类。任何大于 \(\ell\) 的素数范数都必须避开这个类；若同时用两个平方根，\(Q_n\ne0\bmod\ell\) 时会有两个禁类。

对一组这样的素数的平方自由乘积 \(D\)，用 \(B_D\) 表示每个 \(\ell\mid D\) 都命中其已选禁类的条件。它模
\[
                   M_D=\operatorname{lcm}_{\ell\mid D}(\ell L_\ell)\le D^2
\]
周期，且精确占 \(M_D/D\) 个剩余类。证明时在均匀的模 \(M_D\) 剩余类上，按素数从小到大揭示完整的素数幂分量；到 \(\ell\) 前，因 \(L_\ell\mid\ell-1\)，\(n\bmod L_\ell\) 已知。当前禁类的条件概率正好是 \(1/\ell\)，先前的事件也已确定。逐级相乘即可，不需要假设各 \(L_\ell\) 互素。所以任意区间一致有
\[
                   \#\{n\in I:B_D\}=X/D+O(D).                      \tag{3}
\]

记 \(\mathcal P(y)\) 为上述不超过 \(y\) 的好素数。存在绝对常数 \(\alpha>0\)，使大于 \(X^\alpha\) 的素数范数项数至多
\[
      O\!\left(X\prod_{\ell\in\mathcal P(X^\alpha)}(1-1/\ell)+X^{2/5}\right).        \tag{4}
\]
具体取 \(D_0=X^{1/10}\)，用 Selberg 上界筛的平方权，权支撑在 \(m\le D_0\) 的好素数平方自由积上，\(|w_m|\le1\)，\(w_1=1\)。把每个 \(n\) 命中的好素数的乘积作为筛对象，(3) 给出精确主密度 \(1/D\)，两权展开总误差 \(O(\sum_{a,b\le D_0}[a,b])=O(D_0^4)\)。优化后的主项是 \(X/G\)，其中 \(G=\sum_{m\le D_0}1/\varphi(m)\)，且 \(m\) 仅由 \(\mathcal P(X^\alpha)\) 中互异素数组成。不限 \(m\) 的和是 \(\prod(1-1/\ell)^{-1}\)。按其权重归一化后，各素数以概率 \(1/\ell\) 独立出现，\(\mathbb E\log m\le C\log(X^\alpha)\)，用的是切比雪夫估计 \(\sum_{p\le y}(\log p)/p\ll\log y\)。取充分小的绝对 \(\alpha\) 使此期望不超过 \(\tfrac12\log D_0\)，Markov 不等式得到所需的 \(G\) 下界。[Selberg 平方权与主项公式](https://kskedlaya.org/ant/chap-selberg.html)

固定 (2) 的全部参数，只有固定的有限个素数因 \(10bqe\) 被排除。素数模 8 的 Mertens 定理给出乘积 \(O_{b,q,e}((\log X)^{-1/2})\)。在前 \(X\) 项中，\(|P_n^2-2Q_n^2|\le X^\alpha\) 的项数为 \(O_{\rm model}(1+\log X)\)，因为 \(T^{2n}\) 的系数 \((a/b)^2-2(10^{E_0})^2\) 非零。因此每张固定斜坡延拓的前 \(X\) 项中只有 \(O_{\rm model}(X/\sqrt{\log X})\) 项有素数范数。[Williams 的等差数列 Mertens 定理](https://people.math.carleton.ca/~williams/papers/pdf/057.pdf)

### 把两个平方根都纳入筛

为保持多素数交集有精确密度，每次揭示 \(n\bmod\ell\) 后一律禁去两个不同类。若 \(Q_n\ne0\bmod\ell\)，用两个真实平方根；若 \(Q_n=0\bmod\ell\)，用 \(P_n=0\) 和 \(P_n=1\bmod\ell\)。第二个是临时附加的类。指数坐标一个完整周期中，\(10^{qt_0}T^n=1\bmod\ell\) 至多有一个类，且指定 \(P_n=1\) 在其中恰有一个线性解。因此临时附加类在长度 \(X\) 的区间中至多误删 \(1+X/(\ell L_\ell)\) 项。

只用 \(Y_0<\ell\le X^\alpha\)、\(L_\ell>\ell^{1/6}\) 的好分裂素数。全部误删至多 \(O(X^\alpha+X Y_0^{-1/6})\)。两个禁类的交集密度由同一个逐素数揭示证明给出 \(2^{\omega(D)}/D\)，区间误差至多 \(2^{\omega(D)}D\le D^2\)。对这些素数应用前述 Selberg 证明，改用 \(D_0=X^{1/15}\) 和 \(g(\ell)=2/\ell\)，总余项 \(O(D_0^6)=O(X^{2/5})\)。主项至多绝对常数乘 \(X\prod(1-2/\ell)\)，因为 Euler 权重下的期望变为 \(\sum (2\log\ell)/\ell\ll\log(X^\alpha)\)。必要时将固定 \(\alpha>0\) 取得更小。这一论证给出大于 \(X^\alpha\) 的真素数项数上界
\[
 O\left(X\prod(1-2/\ell)+X Y_0^{-1/6}+X^{2/5}\right).                \tag{5}
\]

### 随机附加根保留固定斜坡的完整对数节省

对于固定 (2)，前 \(X\) 项中有素数范数的项至多为 \(O_{\rm model}(X/\log X)\)。以下给出统一的有限筛式。选任意好分裂素数集合 \(\mathcal P\subseteq[7,X^\alpha]\)，要求 \(L_p>p^{1/6}\)。置 \(V_{\mathcal P}=\prod_{p\in\mathcal P}(1-2/p)\)。大于 \(X^\alpha\) 的素数范数项在任一长 \(X\) 区间中至多
\[
                      O(XV_{\mathcal P}+X^{1/2}).                         \tag{5a}
\]
这里 \(\alpha>0\) 是固定的充分小绝对常数，隐常数不依赖斜坡、筛池和区间。该式免去 (5) 中直接求和所有人工类的误删项。

对每个 \(p\in\mathcal P\) 及每个使 \(Q_n=0\bmod p\) 的 \(n\bmod L_p\) 类，在 \(\mathbb F_p^\times\) 中均匀选择附加的 \(P_n\) 禁值。各素数的选择独立，选择后各剩余类的禁值固定。仍对 \(Q_n\ne0\bmod p\) 用两个真根。给定有素数范数 \(>X^\alpha\) 的 \(n\)，若 \(p\mid Q_n\)，则 \(P_n\not\equiv0\bmod p\)，从而它在这一素数上的保留概率是 \((p-2)/(p-1)\)。不同素数下的独立性使其在整个增补筛中的保留概率恰为 \(1/H(n)\)，其中
\[
  H(n)=\prod_{p\in\mathcal P,\;p\mid Q_n}\!\left(1+\frac1{p-2}\right)
      =\sum_{d\mid \prod_{p\in\mathcal P}p,\;d\mid Q_n}h(d),
   \qquad h(d)=\prod_{p\mid d}(p-2)^{-1}.
\]
因此真素数项数至多为所有增补筛保留项的 \(H(n)\) 加权和的期望。

现在固定一次全部禁值的选择，并固定上式的平方自由 \(d\)。对 \(p\mid d\)，因为 \(p\nmid10\)，\(Q_n\equiv0\) 等价于 \(10^{qt_0}T^n\equiv1\bmod p\)，为空或为唯一的 \(n\bmod L_p\) 类。因此 \(d\mid Q_n\) 为空或为单一进程 \(n=n_0+M_dj\)，其中 \(M_d=\operatorname{lcm}_{p\mid d}L_p\)，\(M_1=1\)；此处 \(M_d\) 仅表示这些阶的最小公倍数。

在该进程内只用 \(\mathcal P\) 中不整除 \(M_d\) 的素数 \(p\)。对于这些 \(p\)，映射 \(j\mapsto n\bmod p\) 为双射，指数坐标则由 \(j\bmod (L_p/\gcd(L_p,M_d))\) 确定。这个新周期仍整除 \(p-1\)。因此对任意剩余素数的平方自由乘积 \(m\)，按素数升序揭示 \(j\) 的剩余类，各禁事件的交集密度仍精确为 \(2^{\omega(m)}/m\)。其周期至多 \(m^2\)，余数类的个数至多 \(2^{\omega(m)}m\)。原区间在 \(j\) 轴上有实长度 \(X/M_d\)，用每个剩余类的实际项数与实长度除以周期相差至多 1 来计，得到
\[
 A_m=(X/M_d)\,2^{\omega(m)}/m+O(2^{\omega(m)}m).
\]
余项不依赖 \(d\)，也没有使用 \(M_d\) 与各个 \(L_p\) 互素。即使 \(M_d>X\)，此式仍然成立。

沿用 (5) 的 Selberg 平方权，从主项密度中删去 \(p\mid M_d\) 的代价为
\(\Xi(M_d)=\prod_{p\in\mathcal P,\;p\mid M_d}(1-2/p)^{-1}\)。对这个 \(d\) 的增补筛保留数至多
\[
       O\!\left(\frac{X}{M_d}V_{\mathcal P}\Xi(M_d)+X^{2/5}\right).
\]
第一项使用实长度 \(X/M_d\)。第二项完全吸收区间端点误差。权与主项的常数对删过的素数池也一致，因为估计 Euler 权重时用的是整个素数集的 \(\sum_{p\le X^\alpha}2\log p/p\) 上界。

乘 \(h(d)\) 后对全部 \(d\) 求和。因 \(p\ge7\)，有 \(\Xi(M)\le\sqrt M\)。若 \(d>1\) 且最大素因子为 \(\ell\)，则 \(M_d\ge L_\ell>\ell^{1/6}\)，从而
\[
  \sum_d h(d)\frac{\Xi(M_d)}{M_d}
   \le 1+\sum_{\ell\in\mathcal P}
      \frac{\ell^{-1/12}}{\ell-2}\prod_{p\in\mathcal P,\;p<\ell}
           \left(1+\frac1{p-2}\right)\ll1 .
\]
最后一步只用乘积 \(O(\log(2\ell))\)：它与普通 Mertens 乘积至多差一个绝对因子。同样 \(\sum_d h(d)\ll\log(2X)\)，故总余项 \(O(X^{2/5}\log(2X))\) 被 (5a) 吸收。这些界与固定的随机禁值无关，取期望即完成证明。

固定模型时，排除的 \(p\mid 10bqe\) 只有有限个。固定整数 \(T>1\) 后，在 \([Z,2Z]\) 的低阶素数 \(L_p\le p^{1/6}\) 均整除 \(\prod_{j\le(2Z)^{1/6}}(T^j-1)\)，个数 \(O_T(Z^{1/3})\)，故其倒数和有限。对所有其余分裂素数自 7 筛起，由 Williams 定理 \(V_{\mathcal P}\ll_{\rm model}1/\log X\)；先前的增长估计补回至多 \(O_{\rm model}(1+\log X)\) 个小范数项，得到本节开头的固定参数结论。

### 随尺度变化的坏素数

先对 \(\log\lambda\le k^2\) 的单表应用 (5)。此时 \(\log(2+|qe|)\ll k^2\)。记 \(J=qsd\le N^{O(1)}\)，则 \(L_p=\operatorname{ord}_p10/\gcd(\operatorname{ord}_p10,J)\)。在 \([Z,2Z]\) 内，\(\operatorname{ord}_p10\le Z^{1/3}\) 的素数整除 \(\prod_{j\le Z^{1/3}}U_j\)，共有 \(O(Z^{2/3})\) 个。若原始阶较大且 \(p\mid b\)，该阶整除 \(s\mid J\)；若原始阶较大且 \(L_p\le p^{1/6}\)，则 \(\gcd(\operatorname{ord}_p10,J)\gg Z^{1/6}\)。两种情况下均有 \(\log\gcd(p-1,J)\gg\log Z\)。

为估计这些坏素数的倒数和，把 \(\log\gcd(p-1,J)\) 展为所有同时整除 \(p-1,J\) 的素数幂 \(u^a\) 的权 \(\log u\) 之和。对 \(m=u^a\le\sqrt Z\) 用 Brun–Titchmarsh 计数 \(p\equiv1\bmod m\)，得 \(O(Z/(\varphi(m)\log Z))\)；其权重和满足
\[
    \sum_{u^a\mid J}\frac{\log u}{\varphi(u^a)}
      \le\sum_{u\mid J,\;u\ \mathrm{prime}}\frac{u\log u}{(u-1)^2}
      \ll \log\log N .
\]
对 \(u\le(\log N)^2\) 这是切比雪夫估计，对较大的 \(u\) 则用 \(\sum_{u\mid J,\;u\ \mathrm{prime}}\log u\le\log J\)。对 \(\sqrt Z<m<2Z\) 用 \(O(Z/m)\)，且 \(\sum_{u^a\mid J}\log u=\log J\)。故坏素数在该二进区间中的倒数和为
\[
 O\left(Z^{-1/3}+\frac{\log\log N}{(\log Z)^2}
                    +\frac{\log N}{\sqrt Z\log Z}\right).
\]
从 \(Y_0=(\log N)^{12}\) 开始求和，总损失 \(O(1)\)。同样，\(p\mid 10qe\) 且 \(p>Y_0\) 的倒数和为 \(O(k^2/Y_0)\)。[加权乘法阶估计](prime-window-order-sieve.md)

在任意连续的 \(X\ge N^\varepsilon\) 个指标内（固定 \(\varepsilon>0\)），对 \((Y_0,X^\alpha]\) 中的好分裂素数，Williams 的 Mertens 定理给
\[
      \prod_{Y_0<\ell\le X^\alpha,\ \mathrm{good}}(1-2/\ell)
        \ll \frac{\log Y_0}{\log(X^\alpha)}
        \ll_\varepsilon\frac{\log\log N}{k}.
\]
式 (5) 的误删项也在这个界内。每张实际碰撞表只能占 \(O_\varepsilon(X(\log\log N)/k)\) 个真实素数位置。其覆盖区间可取 \(0\le n<X=1+\lceil r/(sd)\rceil\)，自然有 \(X\gg N^{1/120}\)；使用两端之间的更短区间时也可按其实际长度使用同一估计。原行满足 \(|P-\sqrt2Q|\ge1/(10N)\) 及 \(Q\ge10^q-1\)，所以其素数范数都超过所用筛限。固定延拓参数的界由 (5a) 进一步给至 \(O_{\rm model}(X/\log X)\)。

### 普通周期迫使真实标签与截距周期有公因子

现在另用原行的输入 \(b\mid U_{qt}U_h\)，其中 \(h\le B<q\) 为该行有理截距的十进周期。若 \(g=\gcd(u,v),\ l=[u,v]\)，则
\[
   U_u U_v\mid U_g U_l,\qquad U_g U_l\mid U_{lU_g}.
\]
第一步用 \(\gcd(U_u,U_v)=U_g\) 和 \(U_u,U_v\mid U_l\)。第二步把 \((1+U_l)^{U_g}-1\) 作二项展开，\(U_g\mid U_l\)。因 \(\gcd(q,h)=1\)，在规范选择 \(p=\operatorname{ord}_b10=s\lambda\) 时得到
\[
 p\mid q[t,h]U_{(t,h)},\qquad s\mid[t,h],\qquad
 \frac{\lambda}{\gcd(\lambda,q[t,h]/s)}\ \bigm|\ U_{(s,t,h)}.           \tag{6}
\]
最后一步用了 \(\lambda\mid U_s\)；\(s\mid[t,h]\) 已由原行的半分母阶给出。

对每个 \((i,q)\)，取 \(m\) 为 \(\lambda\) 中所有大于 \(r\) 且不同于 \(q\) 的素数的完整幂之积。由 \((m,q[t,h])=1\)，其阶 \(L=\operatorname{ord}_m10\) **同时整除每条此源真实标签 \(t\) 和该行的截距周期 \(h\)**（约定模 1 的阶为 1）。特别地，\(L>B\) 的源完全不贡献；对每个固定候选 \(q\)，满足 \(L\ge N^\gamma\) 的源合计组平均 \(O(N^{1-\gamma})\)，因为每源至多有 \(\lfloor(r-1)/L\rfloor\) 个标签。此幂节省适用范围由真实提升分母显式确定，且未以范数素性作为证明输入。

### 两条标签的共同因子与大 GCD 集定理

在任意一个源和候选内，(6) 给每条标签一个 \(A_t\mid\lambda\)，满足 \(A_t\le q[t,h]/s\le Hr\le N^{3/5}\) 且 \(\lambda/A_t\mid U_{(s,t,h)}\)。对任意两条标签 \(t,t'\)（可以相同），\(\lambda/[A_t,A_{t'}]\) 同时整除 \(U_{(s,t,h)}\) 与 \(U_{(s,t',h')}\)。因此
\[
         U_{(s,t,t')}\ge \frac{\lambda}{[A_t,A_{t'}]}
               \ge \frac{\lambda}{N^{6/5}}.                              \tag{7}
\]
当 \(\lambda\ge NR/16=N^{7/5+o(1)}\) 时，(7) 说明 \(\gcd(s,t,t')\gg\log\lambda\)，常数绝对。取所有非空模 \(s\) 类在 \([1,s]\) 中的代表元集合 \(\mathcal A\)（零类由 \(s\) 代表），其元素两两最大公因子至少为 \(c\log\lambda\)。Green–Walker 定理表明：若 \(A\subset [Z,2Z]\) 中所有对的最大公因子至少为 \(D\)，则 \(|A|\ll Z/D\)。这是该定理取密度 1、两集合相同的情形。分解 \([1,s]\) 为二进区间，几何求和给
\[
                  |\mathcal A|\ll s/\log\lambda .                         \tag{8}
\]
此处应用的全部标签来自物理源，截距可以逐标签不同。[Green–Walker, *Extremal problems for GCDs*, Theorem 1.1](https://doi.org/10.1017/S0963548321000092)

若 \(\log\lambda\ge k^2\)，(8) 乘每表至多 \(1+r/s\) 个标签，直接给每源 \(O(r/k^2)\) 条行；同理得到开头的固定幂子族。若 \(\lambda\ge NR/16\) 而 \(\log\lambda<k^2\)，则每源至多 \(O(s/k)\) 张非空表。每表各相邻标签差 \(sv\) 的 \(v\) 之和至多 \(r/s\)，故初次删去的末行和长后继每源合计 \(O(S/k+r/(Kk))\)。每张有碰撞的表任取一次碰撞，(5) 控制整表；各表的延拓长度之和为 \(O((s/k)(1+r/s))=O(r/k)\)，真素数行合计 \(O(r(\log\log N)/k^2)\)。其余保留行在每个实际终点只可能来自一个候选，总费用 \(N(r-1)\)。最后，\(K<\lambda<NR/16\) 的组平均由[第一次有理分离](prime-window-lagwise-templates.md)界为 \(O(N(S/r+1/K+1/P_0))\)。按 \(P_0(r-1)\) 归一化并汇总即得 (1)。在原父表具有共同时间块时，两端实际标签之间的整数延拓也能转移 \(k\) 间距，可参见[共同时间块上的计数](prime-window-block-period-height.md)。

[Lean 算术核验](Formal/DecimalBlocks/PrimeWindowRampFactors.lean)覆盖两阶指数乘积的提升、分母约消、大素数部分的共用阶、带符号素范数对禁根的排除、有限域仿射禁根唯一性、附加禁类的互异性、两标签公因子与斜坡的整数延拓。Selberg 筛、Green–Walker 定理的应用、坏素数估计与有限表合计采用本文证明。

### 有限参数模型中，小分裂素数可全部缺失

取素数 \(4k\le s\le8k\)，令 \(V=10^s-1,\ b=V^2,\ \lambda=V\)。取小绝对常数 \(c_0>0\)，令 \(D\) 为不超过 \(c_0k\) 的所有模 8 等于 1 或 7 的素数之积。没有这样的素数整除 \(V\)，因为它的十进阶小于素数 \(s\)，若再整除 \(s\) 就只能为 1；此时该素数必须整除 9。取 \(a=V-D\)，则 \((a,b)=1\)。把 \(a/b\) 指定为参照**端点**的相位。若将参照标签定为 \(t_0\)，相应源分子的剩余类是 \(10^{-qt_0}a\bmod b\)，逆元存在。

端点处 \(\rho=U_sa/b=1-D/V\)，选择逼近 \(c/d=1\) 得 \(e=\lambda(c-d\rho)=D\)。切比雪夫估计给 \(D\le\exp(O(c_0k))\)，故对适当的 \(c_0\)，\(0<e/\lambda\ll 1/(Nqr)\)。这里的提升分母介于 \(N^4-1\) 和 \(N^8-1\) 之间。若 \(t_0\) 是 \(s\) 的倍数，随后各 \(t=t_0+sn\) 也满足 \(b/\gcd(b,U_{qt})\mid V\)，与短截距周期的整除约束相容。然而全部不超过 \(c_0k\) 的分裂素数都被筛池条件 \(\ell\nmid e\) 排除，对应的双根 Euler 乘积损失为 \(\asymp\log k\)。该模型仅证明允许的有理参数会缺失这批筛素数；它没有给出固定 \(\sqrt2\) 的真实内点或素数范数。
