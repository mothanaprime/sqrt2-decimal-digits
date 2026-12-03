# 一个短平移怎样控制同一模板的全部标签

在固定的 $\sqrt2$ 上，考虑[平行短边归约](prime-window-near-periods.md)得到的素数范数原行。设 $N=10^k$，$r=\lfloor N^{1/10}\rfloor$，$H=\lfloor\sqrt N\rfloor$，$Y=H/r$，$Y/2<q\le Y$ 为素数。每条所计行有有理模板 $\zeta$，其约分母剔除 $2,5$ 后为 $b>1$，实际周期 $s=\operatorname{ord}_b(10)\le S=O(N^{3/64})$。写 $U_g=10^g-1$。对正约数 $g\mid s$ 定义
$$
   L=s/g,\qquad M_g=b/\gcd(b,U_g).
$$
$M_g$ 是同一循环小数相隔 $g$ 位的两个尾数之差的既约分母。$g$ 可以依赖模板，跨度 $g$ 自身无需产生素数行。

**定理。** 固定 $0<\nu<3/64$。每个候选 $q$、每个充分大的 $k$，凡模板具有某个 $g\mid s$ 满足 $L\ge N^\nu$、$M_g\le N^2$，其**全部原始素数行**的组平均至多为
$$
                       N^{1-\nu/2+o(1)} .
$$
例如 $L\ge N^{1/40}$ 给 $N^{79/80+o(1)}$。完整的 $b$ 可以远大于 $N^2$，某条被计入的原行，其实际滞后 $qt$ 也不必是 $g$ 的倍数。对固定整数 $z\ge2$，若 $M_g\le N^{z/(z-1)}$，相应上界为 $N^{1-\nu(z-1)/z+o(1)}$。若只要求 $M_g\le N^C$，任意固定 $C>0$ 仍得 $O_{\nu,C}(N^{1-\delta})$，其中 $\delta(\nu,C)>0$。显式指数仅用整数计数；最后一项引用 Bourgain 的子群指数和。

## 两个相位都可以平均

对每个不同的 $\zeta$，取其所见原行的最早起点 $u$ 与最晚右端 $v$，令 $T=v-u+1$。模板分母整除 $10^u U_s$，且 $|\sqrt2-\zeta|<2/(N10^v)$，两条信息可以来自两条不同的边。任意两个不同模板的包络 $[u,v]$ 交长至多 $2S+O(1)$。否则二者之差乘 $10^{\max(u,u')}U_s U_{s'}$ 是绝对值小于 1 的整数。每条包络长 $>Y/2$，各从两端缩去 $2S+3$ 后两两不交，故 $\sum_\zeta T=O(N)$。[模板逼近和分母的来源](prime-window-near-periods.md) · [包络的详细计数](prime-window-template-orbits.md)

写 $10^u\zeta\bmod1=a/b$、$(a,b)=1$。令 $x_n=a10^n/b\bmod1$；以 $E_b(\varepsilon)$ 记独立均匀选 $n,m\bmod s$ 时 $\|x_n-x_m\|\le\varepsilon$ 的概率。由 $|p-\zeta Q|<3/N$，原行要求 $x_{i-u}$ 与 $x_{i-u+qt}$ 距离小于 $3/N$。按 $i-u,t\bmod s$ 填满周期计数。由于 $q>s$ 为素数，$(i-u,t)\mapsto(i-u,i-u+qt)$ 是模 $s$ 的双射。$T,r-1\gg s$，所以该模板在这一组中共有至多
$$
    \lceil T/s\rceil\lceil(r-1)/s\rceil s^2 E_b(3/N)
       \ll T r E_b(3/N)
$$
条实际行。集合中的空位只增大这个上界。除以 $r-1$ 并合计包络即可。因此这里可直接估计**独立的两个**轨道点靠近的概率。

## 先消去同一剩余类里的等距点

令 $s_*=\operatorname{ord}_{\operatorname{rad}(b)}(10)$、$K=s/s_*$、$b'=\gcd(b,U_{s_*})$。有 $b'=b/K$、$\operatorname{rad}(b')=\operatorname{rad}(b)$ 且 $\operatorname{ord}_{b'}(10)=s_*$。事实上对每个奇素数 $p\mid b$，用 LTE 可得 $10^{s_*}$ 模 $p^{v_p(b)}$ 的阶恰是 $p^{v_p(b/b')}$。这些素数幂两两互素，故 $\langle 10^{s_*}\rangle$ 共有 $b/b'=K$ 个元素，恰填满模 $b'$ 为 1 的剩余类。原轨道映到模 $b'$ 的每一纤维在圆上都是 $K$ 个等距点。对两个独立点，固定它们在模 $b'$ 的像，两个提升的差均匀落在一个 $K$ 点等距网格上。当 $2K\varepsilon<1$ 时有精确恒等式
$$
                      E_b(\varepsilon)=K^{-1} E_{b'}(K\varepsilon).       \tag{1}
$$
本项目 $K\le S$，所以 $\varepsilon=3/N$ 满足条件。$b'$ 上的陪集分子是 $a\bmod b'$。[等距纤维的有限阶计算](prime-window-template-orbits.md)

置 $g'=\gcd(g,s_*)$、$e=g/g'$、$W=s_*/g'=Le/K$、$M'=b'/\gcd(b',U_{g'})$。这一步的关键是
$$
              M'K\le M_g e,\qquad M'/W\le M_g/L.                      \tag{2}
$$
写 $A=\gcd(b,U_g)$、$A'=\gcd(b,U_{g'})=\gcd(b',U_{g'})$。每个 $p\mid A$ 的 $\operatorname{ord}_p(10)$ 同时整除 $g,s_*$，故 $p\mid U_{g'}$。奇素数的提升公式给 $v_p(U_g)-v_p(U_{g'})=v_p(e)$，于是 $A/A'\mid e$。由 $M'K/M_g=A/A'$ 得 (2)。同时 $M'\mid M_g$，因为 $\gcd(b',U_{g'})=\gcd(b',U_g)$ 且 $b'\mid b$。

## 用一个平移的所有倍数估计近点对

在模 $b'$ 的轨道上，把圆均分为 $J=\lfloor N/(3K)\rfloor$ 格，格长在 $[3K/N,6K/N]$。两个距离至多 $3K/N$ 的点落在同格或相邻格，边界采用半开区间。设各格质量为 $w_c$。独立近点率至多 $3\sum_c w_c^2$，因为 $2w_c w_{c+1}\le w_c^2+w_{c+1}^2$。现在只在**指数模 $g'$ 相同**的两点中比较同格率。对每个格，其条件质量的平方均值至少为无条件质量的平方。由此有
$$
 E_{b'}(3K/N)\le 3\mathbb E_{j\bmod W}
          \Pr_{n\bmod s_*}\!\left(\left\|
               \frac{a10^n(10^{g'j}-1)}{b'}\right\|\le6K/N\right).    \tag{3}
$$
分类是为了制造可消去的公共因子。对各格的平方求和，就能直接控制近点对数，整个转换无需再取平方根。

固定 $j$ 后，(3) 中的差均匀落在既约分母 $B_j=b'/\gcd(b',U_{g'j})\mid M'$ 的一个乘法陪集上。记其阶为 $m_j$，约定 $\operatorname{ord}_1(10)=1$。对每个 $p\mid b'$，或者 $p\mid U_{g'j}$、$\operatorname{ord}_p(10)\mid g'j$，或者 $p\mid B_j$、$\operatorname{ord}_p(10)\mid m_j$。由于 $s_*$ 正是这些模素数阶的最小公倍数，$W\mid j m_j$。对每个固定 $0<\lambda\le1$ 得
$$
 \frac{W}{\gcd(W,j)}\mid m_j,\qquad
 \mathbb E_j m_j^{-\lambda}\le W^{-\lambda}\tau(W).                    \tag{4}
$$
末式用 $\gcd(W,j)^\lambda\le\sum_{d\mid W,\,d\mid j}d^\lambda$。取 $j=0$ 时 $B_j=m_j=1$，计入一次概率 1。

## 小整数的乘积给出的显式指数

固定 $B=B_j>1$。若 (3) 所计陪集有 $D$ 个点落进零点邻域，取其非零整数代表 $|y|\le 6KB/N$。固定整数 $z\ge2$，$z$ 个代表的乘积模 $B$ 只有至多 $m_j$ 个可能值。每个剩余类在乘积范围内至多有 $O_z(1+K^z B^{z-1}/N^z)$ 个整数提升。每个非零提升至多有 $N^{o(1)}$ 种带符号的有序分解，用到 $B\le M_g\le N^C$ 及固定阶约数函数界。因此
$$
 \frac{D}{m_j}\ll_{z,C} N^{o(1)}
        (1+K^z (M')^{z-1}/N^z)^{1/z}m_j^{-(z-1)/z}.
$$
$B=1$ 时右端亦控制 1。[短代表的有限乘积计数](prime-window-template-orbits.md)

依次代入 (4)、(3)、(1)，取 $z$ 次幂后右侧除去 $N^{o(1)}$ 为
$$
 \frac{1}{K^zW^{z-1}}+\frac{(M'/W)^{z-1}}{N^z}
 \le \frac{1+M_g^{z-1}/N^z}{L^{z-1}} .                              \tag{5}
$$
这里用了 (2) 和 $KW=Le\ge L$。这就证明显式指数。还有一个直接的格点界：原模数上每个指数模 $g$ 的类只在模 $\gcd(b,U_g)$ 的一个剩余类内取值；单位圆上的 $L$ 个可能位置间距至少 $1/M_g$。故任何一条长 $6/N$ 的弧所占比例至多 $(1+6M_g/N)/L$。

## 任意固定多项式范围

若 $K\ge N^{\nu/4}$，(1) 已给幂次节省。否则 $W\ge N^{3\nu/4}$。由 (4) 前的整除式，$m_j<N^{\nu/4}$ 的 $j$ 所占比例至多 $N^{-\nu/2+o(1)}$。其余 $j$ 满足 $N^{\nu/4}\le m_j\le B_j\le N^C$。在傅里叶低频 $1\le h\le N^{\nu/16}$ 上约去 $\gcd(h,B_j)$ 至多让陪集的阶损失该因子，仍有 $\ge N^{3\nu/16}$ 项。Bourgain 对任意整数模和原始加法角色的子群定理遂给一致幂次消去。用非负 Fejér 核控制长度 $12K/N$ 的弧即可，因为 $N^{\nu/16}K/N=o(1)$。将两类 $j$ 的贡献代回 (3) 即得结论。[Bourgain 对任意模子群的公式 (1)](https://www.numdam.org/articles/10.1016/j.crma.2007.01.019/) · [短弧推导](prime-window-template-fourier.md)

这给剩余模板一个可检验的必要条件。任取固定 $\nu,C>0$，具有约数 $g\mid s$ 使 $s/g\ge N^\nu$、$M_g\le N^C$ 的模板都可以整张计费。周期仅为 $N^{o(1)}$ 的模板、对所有这类平移都保有大分母的模板，以及非平行矩形的原行，仍须控制。这里的 $s$ 是十进制周期；Pell 单位模公共导子的射影阶用于前一步提取矩形。

[Lean 文件](Formal/DecimalBlocks/PrimeWindowTemplateDifferences.lean)检验同余纤维内的配对、相邻格计费、同格平方和、公共平移因子的整除、剩余模阶的约分，以及 (2) 最后的交叉相乘。等距纤维的 LTE 输入另见[轨道模块](Formal/DecimalBlocks/PrimeWindowTemplateOrbits.lean)。完整渐近装配、模素数分类及外部指数和定理使用本文的书面证明。
