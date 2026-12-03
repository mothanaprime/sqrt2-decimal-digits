# 困难平方剩余类的段数，以及固定根的素数范数实现

取素数 $q\asymp N^{2/5}$、$G=10^q-1$、$L=\lfloor\sqrt q\rfloor$、$A=10^L$、$1\le V\le B=(N+1)^2$。对单位平方剩余类 $z\bmod G$，令 $s(z)$ 是实现下式的最少项数：
$$Vz\equiv\sum_{j=1}^{s}c_j10^{v_j}\pmod M,\qquad |c_j|\le A,\quad M\mid G,\quad G/M\le10^{q/10}.$$
各类可以独立选分母、模数和全部相位；允许 $V,M$ 不互素。记 $M_* =\min\{M:M\mid G,\ G/M\le10^{q/10}\}$ 和 $s_*=\lceil\log_{10}(M_*)/L\rceil$。

**覆盖阈值。** 每个 $z$ 满足 $s(z)\le s_*$。对均匀单位平方剩余类（等价于均匀地取单位 $a\bmod G$ 再取平方），有绝对常数 $c,C>0$，使
$$\Pr\{s(z)<s_* - C\sqrt q/\log q\}\le 10^{-c q/\log q}.$$
对于固定项数 $m$，更有 $\Pr\{s(z)\le m\}\le10^{-\log_{10}M_*+O(q/\log q+m\sqrt q)}$。因 $0.9q+o(1)\le\log_{10}M_*\le q$，即便分母和模数都自由选择，典型平方剩余类仍需约 $(\log_{10}M_*)/\sqrt q$ 段。

**固定根的实现。** 固定一次尺度、一个 $d=qt$ 和 $i\ge1$，令 $Q_0=10^i(10^d-1)$。对任意预先指定的整数 $J\ge1$，放宽为
$$Q=UQ_0,\qquad U>0,\qquad U\equiv1\pmod J.$$
在 $X<P+\sqrt2 Q<2X$、$1/(3N)<P-\sqrt2Q<1/(2N)$ 这个观察带中，只计 $P,Q>0$ 为整数且 $P^2-2Q^2$ 为正有理素数的行。则 $X\to\infty$ 时，$P\bmod G$ 在全部单位上均匀，故有号范数模 $G$ 的极限分布**正好是上述均匀平方分布**。每个类均有无穷多不同的真素数范数。这些行都完全既约，并在分母 $Q/10,Q,10Q$ 的三步中给出孤立的中间命中（充分大 $X,N$）。因此典型段数的障碍仍能结合固定根、真素数、实际实误差、孤立性以及分母的任意预先指定有限同余检验。这里先定 $N,q,i,t,J$ 再令 $X\to\infty$；分母多出的整数因子 $U$ 可增长。对原题指定的 $U=1$，这一分布定理没有给出估计。

## 短表示的计数上下界

任一 $z$ 的最小非负模 $M_*$ 代表可写为 $s_*$ 个 $10^L$ 进位数字。每个数字小于 $A$，相位取 $0,L,2L,\ldots$，从而得到第一断言。

对固定 $M,V$ 和一个有序的 $m$ 项模板，线性同余 $Vz\equiv a\bmod M$ 至多有 $\gcd(V,M)$ 个解。因为乘积相同的任意两个输入模 $M/\gcd(V,M)$ 相等。缩减 $(\mathbb Z/G)^\times\to(\mathbb Z/M)^\times$ 满射且各纤维等大；后者的平方映射有核大小 $2^{\omega(M)}$，因 $M$ 为奇数且奇素数幂模下 1 的平方根只有 $\pm1$。故在模 $M$ 下得到每个单位平方的概率都是 $2^{\omega(M)}/\varphi(M)$。若原式不足 $m$ 项，用零系数补到 $m$ 项。由 $10^q\equiv1\bmod M$，选相位无需超过 $q$ 种。粗略取 $\gcd(V,M)\le B$，并对 $M,V$ 求并：
$$\Pr\{s(z)\le m\}\le
\frac{\tau(G)B^2\,[q(2A+1)]^m\,2^{\omega(G)}}{M_*}\frac G{\varphi(G)}.\tag{1}$$
这里 $G$ 的 3 进赋值为 2，因为 $(10^q-1)/9=1+10+\cdots+10^{q-1}\equiv q\pmod3$。其余每一素因子 $p$ 满足 $\operatorname{ord}_p(10)=q$，故 $p\ge2q+1$。于是计重数的其余素因子至多 $\log G/\log(2q+1)$，$\log(\tau(G)2^{\omega(G)})=O(q/\log q)$，且 $G/\varphi(G)=O(1)$。对 $m\le s_*=O(\sqrt q)$，(1) 的十进对数至多
$$-\log_{10} M_* + mL + O(q/\log q).$$
取 $m$ 比 $s_*$ 至少低 $C\sqrt q/\log q$ 即得指数尾界。这个定理在原[多段幂次节省](prime-window-many-packets.md)所允许的系数范围顶端测试覆盖能力，且容许更大的分母。

## 真素元在细带中的计数

用 $\mathcal O=\mathbb Z[\sqrt2]$，按 $(\alpha,\alpha')=(P+Q\sqrt2,P-Q\sqrt2)$ 取两个实嵌入。记 $D=Q_0J$。则 $Q\equiv Q_0\pmod D$ 恰等价于所需的 $Q=UQ_0$、$U\equiv1\pmod J$。固定一个满足 $\gcd(P_0^2-2Q_0^2,D)=1$ 的 $P_0\bmod D$。这使 $P_0+Q_0\sqrt2$ 在 $\mathcal O/D\mathcal O$ 可逆，因为逆可用共轭除以范数表示。

取某个正整数 $h$ 使 $\gamma=(3+2\sqrt2)^h\equiv1\bmod D\mathcal O$；存在性来自有限单位群。对每个充分大 $X$ 取 $S=\gamma^n\le\sqrt X<\gamma^{n+1}$（正实嵌入），共轭为 $S^{-1}$。将观察带除以这个单位，得平衡的开矩形
$$X/S<\beta<2X/S,\qquad S/(3N)<\beta'<S/(2N).$$
两个坐标均 $O_D(\sqrt X)$，面积为 $X/(6N)$，单位变换保持面积、范数与指定剩余类。Mitsui 素元定理对固定可逆剩余类与任意这样的凸开集给出加权主项 $c_D X/(6N)+o_{D,N}(X)$，其中 $c_D>0$ 与 $P_0$ 无关。具体在 Kai 论文定理 1.2.1 中用大小参数 $O_D(\sqrt X)$；由于 $D$ 预先固定，范数 $D^2$ 最终满足其对数模数条件。该定理使用两个嵌入上的 Lebesgue 测度，不同的固定归一化仅改变公共常数。[Wataru Kai，Notes on Mitsui’s Prime Number Theorem with Siegel zeros，定理 1.2.1](https://arxiv.org/pdf/2209.11816)

二次域中剩余次数为 2 的素理想形如 $(p)$，其素元为 $p$ 乘单位。观察矩形中 $p=O_N(\sqrt X)$，每个 $p$ 至多 $O_{D,N}(1)$ 个单位可用：对固定 $p$ 及单位的符号，第一实嵌入落在倍率为 2 的区间，实二次域正单位的对数绝对值组成离散格。因此这些素元的总对数权仅为 $O_{D,N}(\sqrt X\log X)$。删去后范数均为有理素数，而且 $X/(3N)<\operatorname{Nm}(\beta)<X/N$。除去对数权，原细带中指定类的对数加权结论给出 $(c_D/(6N)+o_{D,N}(1))X/\log X$ 行。

最后检查条件化后的均匀性。对任一给定 $a\in(\mathbb Z/G)^\times$，满足 $P_0\equiv a\bmod G$ 且范数与 $D$ 互素的 $P_0\bmod D$ 个数相等且为正。对 $p\mid G$，因 $p\mid Q_0$，模 $p$ 的唯一要求为 $p\nmid P_0$，这已由 $a$ 满足；向较高 $p$ 幂提升的个数不随 $a$ 变。对 $p\mid D$ 但 $p\nmid G$，用 CRT 独立选取。如果 $p\mid Q_0$ 可取 $P_0=1\bmod p$；如果 $p\nmid Q_0$ 则 $p$ 为奇数，可取 $P_0=0\bmod p$。在充分大 $X$，真素数范数总与 $D$ 互素，故已数尽所有合格类。这证明 $P\bmod G$ 的分布，并且任一类都出现无穷多不同的素数，因为范数随 $X$ 趋于无穷。

范数为素数自动给出 $(P,Q)=1$，而 $10\mid Q$，因此 $(P,10)=1$。记 $e=P-\sqrt2 Q\in(1/(3N),1/(2N))$。后一步的最近整数距离是 $10e>1/N$（当 $N>10$）。前一步对每个整数 $z$ 都有 $|\sqrt2 Q/10-z|\ge(1-e)/10>1/N$，因为 $P-10z$ 是非零整数。由此得到内点和孤立性。

[Lean 模块](Formal/DecimalBlocks/PrimeWindowPacketCoverage.lean)检查非可逆分母的纤维上界、任意非负整数的分段进位展开、单位作用对观察带与范数的保持、分母乘数的同余关系及前一步对全部整数的严格分离。概率计数和素元渐近采用上述书面证明与外部定理。
