# 接近首击尺度时，乘数的周期片段必须怎样分布？

设 $k$ 为正整数，十进制有 $t$ 位。若 $k\sqrt2$ 的开头 $h$ 位与一个分母为 $q$ 的非负有理相位一致，则
$$
  \left|k\sqrt2-\frac Pq\right|\le 10^{-h},\qquad P\in\mathbb Z .
$$
同一条件也包括在圆上距离至多 $10^{-h}$，以及全 9 对整数的单侧逼近。以下只使用这个不等式，设 $h\ge1$，写 $T=10^h$，$E=1+\log q+\log(1+k/T)$。对 $k$ 的任何一段十进制数位，若它从略过 $u$ 位处开始，长 $\ell\ge1$、周期为 $p\le\ell$，则有绝对有效常数 $C$ 使
$$
       u+\ell\ \le\ C(E+u+p)\log(2+t+\log q).                 \tag{1}
$$
周期指片段内隔 $p$ 位处的数位相同，最后一次重复可以不完整。$u=0$ 时，(1) 控制第一个长周期前缀。例如 [全 7 最小乘数](first-seven-multiplier.md) 满足 $F_7(h)\ll T$，此时乘数开头任一周期为 $p$ 的片段至多 $O((p+1)\log(2+h))$ 位。公式 (1) 还允许乘数和目标分母同时随 $h$ 变化。

**证明。** 令 $U=P+qk\sqrt2$、$D=P^2-2q^2k^2$。$P>0$，$D$ 为非零整数，且
$$
     U\asymp qk,\qquad |D|\ll q^2 k/T,\qquad
     |U-2qk\sqrt2|\le q/T.
$$
取 $v=3+2\sqrt2$，写 $U=\beta v^n$，$1\le\beta<v$。$v$ 是范数 1 的单位，$\beta$ 为代数整数，其另一共轭为 $D/\beta$，故绝对对数高度 $h(\beta)\ll1+\log(1+|D|)\ll E$；同时 $0\le n\ll t+\log q$。

读出 $k$ 最前面的 $u$ 位为整数 $a$，再读片段一个周期为整数 $w$，保留前导零。在十进小数点后写这 $u$ 位，然后无限重复周期。所得有理数为
$$
    \theta=\frac{a(10^p-1)+w}{10^u(10^p-1)}.
$$
它与 $k10^{-t}$ 的前 $u+\ell$ 位按所选写法一致，故距离至多 $10^{-(u+\ell)}$。即使周期全是 9 而 $\theta$ 有两种写法，此界仍然成立。$k$ 首位非零，故 $1/10\le\theta\le1$，$h(\theta)\ll u+p$。

在 $\mathbb Q(\sqrt2)$ 考察
$$
  \Lambda=\frac{\beta}{2q\sqrt2\,\theta}\,v^n10^{-t}-1 .
$$
若它为零，则 $P+qk\sqrt2$ 等于有理数乘 $\sqrt2$，与 $P>0$ 矛盾。由两个近似以及 $u+\ell\le t$，
$$
  |\Lambda|\ll 10^{-(u+\ell)}+(kT)^{-1}\ll10^{-(u+\ell)}.
$$
最后一步用 $k\ge10^{t-1}$、$T\ge10$。Matveev 的实数乘法形式应用于三个正底数 $\beta/(2q\sqrt2\,\theta)$、$v$、$10$，指数为 $1,n,-t$。第一个底数的高度和绝对对数均为 $O(E+u+p)$，后两个底数固定。于是 $-\log|\Lambda|\ll(E+u+p)\log(2+t+\log q)$，给出 (1)。等于 1 的底数可以略去。[Matveev 的原论文](https://www.mathnet.ru/eng/im314)

**覆盖整个乘数。** 若 $k$ 的十进串分成 $J$ 个周期片段，每段周期不超过 $b$，让 $u_j$ 为前 $j$ 段的总长，$u_0=0$。式 (1) 给出
$$
      u_j+E+b\le(1+C\log(2+t+\log q))(u_{j-1}+E+b).
$$
从而
$$
     J\ge \frac{\log(1+t/(E+b))}
                   {\log(1+C\log(2+t+\log q))}.                \tag{2}
$$
例如，固定 $0<\varepsilon<1$。只要
$$
   \log q\le h^{1-\varepsilon},\quad
   k\le 10^h\exp(h^{1-\varepsilon}),\quad b\le h^{1-\varepsilon},
$$
则 (2) 给出 $J\ge(\varepsilon-o(1))\log h/\log\log h$。这里 $|D|\ge1$ 又给 $k\gg T/q^2$，所以 $t=h+O(h^{1-\varepsilon})$。这也允许输出的 $h$ 位本身选取周期 $p'\ll h^{1-\varepsilon}$，因为可取 $q=10^{p'}-1$；固定倍数因子不改变前导系数 $\varepsilon$。当 $q,k/T,b$ 都有固定上界时，前导系数可取 1。具体到齐字段，即得到乘数数位变化次数的有效下界。

固定二阶递推数列的数位块已有利用对数线性形式的结果，Bugeaud、Cipu、Mignotte 对 Fibonacci 和 Lucas 数详细研究了此问题。上述推导显式保留了变动 Pell 范数、目标分母和输入周期的代价，将证书统一到全部合格乘数。对纯十幂本身，Bennett–Bugeaud 的有效定理已给出比直接代入 (1) 更强的指数。[Bugeaud、Cipu、Mignotte 原文](https://irma.math.unistra.fr/~bugeaud/travaux/Ribfinal1.pdf) · [Bennett–Bugeaud 定理 1.2](https://www.impan.pl/shop/en/publication/transaction/download/product/83788#page=3)
