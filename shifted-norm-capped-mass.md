# 固定 √2 轨道的最大素数幂与统一模数

取 $A_n=\lfloor10^n\sqrt2\rfloor$、$u_n=9A_n+7$、$Q_n=9\cdot10^n$、$F_n=u_n^2-2Q_n^2$。令 $M_n$ 为删去 $2,3,5$ 后 $|F_n|$ 中数值最大的完整素数幂，无余因子时取 1。下文的 $d_{n+1}$ 是 $\sqrt2$ 的真实第 $n+1$ 位。

**定理。** 对每个 $\varepsilon>0$，所有正整数 $N,U$ 均满足
$$
\#\{N\le n<2N:d_{n+1}\ne7,\ \log\gcd(|F_n|,U)\ge\varepsilon N\}
\ll_\varepsilon (1+\log U/N)^2. \tag{1}
$$
模数 $U$ 可在看完此段全部范数后任选，只须全段使用同一个。这还将逐段标号可辨识的窗口常数从 1 提高到密度一意义下的 3/2，见末节。素数幂大小另有两个直接推论。

* 给定 $0<\delta<1/2$，下一位非 7 且 $M_n\le N^{1+\delta}$ 的位置在 $[N,2N)$ 内仅有 $O_\delta(N^{2\delta})$ 个。特别地，对任意 $\omega(N)\to\infty$，除去 $o(N)$ 个位置，下一位非 7 时均有 $M_n>N^{3/2}/\omega(N)$。
* 对全部位置，$M_n/n$ 依自然密度趋于 $+\infty$。也就是说，对每个固定 $C$，$\#\{n\le X:M_n\le Cn\}=o(X)$。这用到 Ridout 对连续 7 段长度的控制。

大素数幂可以由小底素数的高次幂产生。式 (1) 约束一个素数幂表能同时解释多少个范数，对同一段里实际底素数的种数未给上界。[逐段模根标号](shifted-norm-prime-power-runs.md)

## 一个首一多项式的整除式

设 $f\in\mathbb Z[X]$ 首一、次数 $d$，$J\ge d$，$v_i$ 为 $J$ 个整数，$g_i$ 同时整除 $U$ 与 $f(v_i)$。有
$$
 \prod_i g_i\mid U^d\prod_{i<j}(v_j-v_i). \tag{2}
$$
取次数依次为 $0,1,\ldots,J-1$ 的多项式 $1,X,\ldots,X^{d-1},f,Xf,\ldots,X^{J-d-1}f$，在各 $v_i$ 处求值。首项系数均为 1，所得矩阵与标准 Vandermonde 矩阵的行列式相同。将前 $d$ 列分别乘 $U$，第 $i$ 行每项均被 $g_i$ 整除，因而可逐行提取 $g_i$。若 $J=d$，直接使用前 $d$ 列即可。

短区间里首一多项式与固定模数的大公因子，也见 Coppersmith–Howgrave-Graham–May 的小根方法。其标准尺度为 $\log X\le(\log b)^2/(d\log U)$，其中 $b\mid U$ 是待寻找的因子界。本题只需式 (2) 给出的数量估计，直接应用于十进制归一分子。此处没有对该行列式技巧或数位应用作发表优先权判断。[May，定理 1.5](https://www.cits.ruhr-uni-bochum.de/imperia/md/content/may/paper/intro_to_coppersmiths_method.pdf)

## 在非 7 位置计数

在包含 $H$ 个连续时刻的区间选择 $J\ge2$ 个下一位非 7 的时刻 $i$。取区间末端时刻 $e$，设 $v_i=10^{e-i}u_i$、$f(X)=X^2-2Q_e^2$。有 $f(v_i)=10^{2(e-i)}F_i$。若 $i<j$ 且 $v_i=v_j$，则 $u_j=10^{j-i}u_i$，因而
$$
 A_j-10^{j-i}A_i=7(10^{j-i}-1)/9.
$$
中间的每一位都必须是 7，与 $d_{i+1}\ne7$ 矛盾。此外 $|u_i-Q_i\sqrt2|\le7$，故 $|v_i-v_j|\le14\cdot10^{H-1}$。式 (2) 给出
$$
 \sum_i\log\gcd(|F_i|,U)\le 2\log U+5H\binom{J}{2}. \tag{3}
$$

令 $B=\log U$，取 $J=\lceil8(1+B/(\varepsilon N))\rceil$。若 $J^2\ge c_\varepsilon N$，直接计数就得到 (1)。其他情形中，对充分大的 $N$，取 $H=\lfloor\varepsilon N/(10J)\rfloor\ge1$。若某个这样的区间含 $J$ 个异常位置，任选恰好 $J$ 个。式 (3) 左侧至少 $\varepsilon NJ$，右侧至多 $2B+\varepsilon NJ/4<\varepsilon NJ$。因此划分 $[N,2N)$ 得到的 $O_\varepsilon(J)$ 个区间各自都少于 $J$ 个异常。有限个小 $N$ 吸收入常数，得 (1)。

## 一个范数中有多少对数质量超出素数幂表

对实数 $Y\ge2$ 设 $V_Y=\operatorname{lcm}(1,\ldots,\lfloor Y\rfloor)$。取 $U=V_Y30^{20N}$，则 $\log U\ll Y+N$。这里用到 $\log V_Y\ll Y$：对每个 $m$，$\log V_{2m}-\log V_m\le\log\binom{2m}{m}\le2m\log2$，在二次幂上求和即可。所有基底素数的完整幂均被 $30^{20N}$ 吸收，因为 $|F_i|\le 7(18\sqrt2\,10^i+7)\le 2^{20N}$ 对 $N\le i<2N$ 成立。式 (1) 因此给出，除 $O_\varepsilon((1+Y/N)^2)$ 个非 7 位置外，均有
$$
 \sum_{p\notin\{2,3,5\}}
  \big(v_p(F_i)-\lfloor\log Y/\log p\rfloor\big)_+\log p
 > \log |F_i|-\varepsilon N. \tag{4}
$$
式 (4) 计算每个素数超过表内最高指数的部分。小于 $Y$ 的素数可能参与。在非 7 位置有 $|u_i-Q_i\sqrt2|\ge1/5$，故 $\log|F_i|=i\log10+O(1)$。取固定且足够小的 $\varepsilon$，(4) 的右侧为正，遂推出第一条关于 $M_i$ 的推论。

## 包括下一位为 7 的时刻

让 $b(n)$ 是从 $n$ 起第一个满足 $d_{b(n)+1}\ne7$ 的时刻。无理性保证它存在。从 $n+1$ 起的 $b(n)-n$ 个数字都是 7，所以
$$
 F_{b(n)}=100^{b(n)-n}F_n,\qquad M_{b(n)}=M_n.
$$
若其长度为 $h$，则 $|u_n-Q_n\sqrt2|\le 9\cdot10^{-h}$。Ridout 定理对固定分母素数 $2,3,5$ 给出，对每个 $\eta>0$，此误差在所有充分晚时刻至少为 $10^{-\eta n}$（可先在指数中取更小的参数）。故 $\max_{N\le n<2N}(b(n)-n)=o(N)$。[Ridout 原文](https://doi.org/10.1112/S0025579300001182) · [本项目的分母估计](ridout-windows.md)

对于每个 $U=U_N$ 满足 $\log U=O(N)$，若某时刻 $n\in[N,2N)$ 有 $\log\gcd(|F_n|,U)\ge\varepsilon N$，其末端 $b(n)$ 也满足同一界。统一有 $N\le b(n)<3N$，把 (1) 用于 $[N,2N)$ 和 $[2N,4N)$（第二段用 $\varepsilon/2$），得末端至多 $O_\varepsilon(1)$ 个，此处常数也依赖 $\log U/N$ 的上界。每个末端在原区间中至多覆盖 $1+o(N)$ 个起点，因此异常时刻合计 $o(N)$。Ridout 同时给出所有 $n$ 上 $\log|F_n|=n\log10+o(n)$。取 $Y=CN$ 即得，(4) 对所有位置仅有 $o(N)$ 个例外；等价地，其左侧与 $\log|F_n|$ 的比值依自然密度趋于 1。标准的二进区间求和给出第二条推论。

## 给同一套逐段标号扩大窗口

选用先前的确定性规则：除去 $2,3,5$，按数值选 $|F_i|$ 的最大完整素数幂 $M_i=p_i^{v_{p_i}(F_i)}$，并取 $\lambda_i=(p_i,u_i/Q_i\bmod p_i)$。不同素数的正次幂不可能相等。为覆盖所有小 $i$，没有剩余素因子时令 $M_i=1$，给它固定的空标号。已有逐位下界保证充分晚时空标号不出现。这里不按最大底素数改选。[原标号、同根素数幂消去及逐位大小下界](shifted-norm-prime-power-runs.md)

**定理。** 给定 $1\le h\le N$，至多
$$
 O\!\left(h(1+10^h/N)^2\right) \tag{5}
$$
个 $n\in[N,2N)$ 在下面的同时判断中有误。其余每个 $n$ 对全部 $1\le d\le h$ 均有
$$
 \lambda_n=\lambda_{n+d}
 \quad\Longleftrightarrow\quad
 d_{n+1}=d_{n+2}=\cdots=d_{n+d}=7 .
$$
举例而言，$h=\lfloor(3/2-\eta)\log_{10}N\rfloor$、$0<\eta<1/2$ 时，例外为 $O_\eta(N^{1-2\eta}\log N)$。也可取
$$
 h=\left\lfloor \tfrac32\log_{10}N-(\tfrac12+\eta)\log_{10}\log N\right\rfloor
$$
而例外为 $O_\eta(N/(\log N)^{2\eta})$，其中 $\eta>0$ 固定，内层 $\log$ 为自然对数。

**证明。** 将所有时刻分为最大连续段。每当从时刻 $i$ 到 $i+1$ 的实际数字非 7，就在两时刻之间切开；相邻两个非 7 可产生只含一个时刻的段。在段内 $u_{i+1}=10u_i$、$Q_{i+1}=10Q_i$、$F_{i+1}=100F_i$。所有候选素数的完整指数、排出的顺序、所选模根都恒定，所以 $M$ 与 $\lambda$ 同时恒定。同段内的判断总正确。

若 $n,j=n+d$ 跨段而标号相同，且两端 $M>Y=7\cdot10^h$，则同一奇素数 $p$ 的根相同。令 $p^e=\min(M_n,M_j)$，整数 $u_j-10^du_n$ 被 $p$ 整除，$u_j+10^du_n$ 不被 $p$ 整除。后者用 $p\nmid 2\cdot10Q_nu_n$ 及 $u_n^2\equiv2Q_n^2\pmod p$。两因子的积等于 $F_j-10^{2d}F_n$，因而 $p^e\mid u_j-10^du_n$。另一方面
$$
 |u_j-10^d u_n|=|9(A_j-10^d A_n)-7(10^d-1)|
 \le 7(10^d-1)<Y.
$$
故两分子成十进比例，整段全 7，与跨段矛盾。若两端都是空标号，也已满足 $M\le Y$。综上，任何错误都跨过至少一个小模数段（即 $M\le Y$ 的段）的边界，且起点距该边界不超过 $h$。

只考虑与 $[N,2N+h]$ 相交的小模数段。除可能的最后一个截断段外，每段的末端 $i$ 均在 $[N,3N]$ 中，并有 $d_{i+1}\ne7$、$M_i\le Y$。用 (4) 或直接取 $U=30^{O(N)}V_Y$ 于 (1)，再覆盖 $[N,4N)$，这样的末端共 $O((1+Y/N)^2)$ 个。这里的 $\log|F_i|\gg N$ 只在末端使用，由非 7 直接保证。每段两个边界，每个边界至多涉及 $h+1$ 个起点，得 (5)。这一步无需估计段长，也未使用 Ridout。式 (5) 沿用原标号，给出密度一的可辨识长度；它允许每个跨段的底素数都不同，指定数位无穷性仍然开放。

[Lean 已验证一般次数的整除式、统一分母后的二次型特例、窗口矛盾和小模数段的边界引理](Formal/DecimalBlocks/ShiftedNormCappedMass.lean)。分块计数、Ridout 输入及密度推论的证明见上文。
