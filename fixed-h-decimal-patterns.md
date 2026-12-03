# 同一尺度全部指定首尾位的 Pell 回返

取 $Q=10^h$，把 $k$ 看成定长 $h$ 位十进制串（容许前导零），令 $\ell=Q-k$，$\alpha=\sqrt2$。对每个固定 $0<\delta\le1$，存在正数 $a_\delta$ 及非负常数 $A_\delta$ 使下列结论对所有充分大的 $H$ 成立。在 **每个** $[H,H+H^\delta]$ 内有一个整数 $h$，令
$$v=\left\lfloor\tfrac14\log_{10}\log H-A_\delta\right\rfloor.$$
任给一个 $v$ 位前缀和一个末位非零的 $v$ 位后缀，同一个 $h$ 都有一个合格中心 $k$ 同时具有这两个指定串，且有一个 $h<I\le h+O_\delta(\log H)$ 满足
$$\|(10^I+Q-k)\alpha\|\le 2Q^{-1}\exp(-a_\delta\sqrt{\log H}).$$
因而有 $0.9\cdot10^{2v}\gg_\delta\sqrt{\log H}$ 个中心，同时分布在每个首位区间和每个允许的末位同余类。这里控制的是中心 $k$ 的位，并没有对 $\sqrt2$ 的给定远处数位作出断言。可取 $n=3h$；原题要求的误差是 $27Q^{-4}$。[之前的同尺度结论](fixed-h-simultaneous-lift.md)

还可以事先指定更长的首尾位以及命中的先后顺序。对每个 $0<\delta\le1$ 存在 $c_\delta>0$。取 $m=v=\lfloor c_\delta\sqrt{\log H}\rfloor$。在尺度区间 $[H,H+H^\delta]$ 给定**任意有序清单**，其中 $m$ 行各指定 $k$ 的前 $v$ 位和后 $v$ 位，末位均非零。则存在一个共同的 $h$，清单第 $i$ 行在 $I_i=h+iS$ 实现，$S=O_\delta(\sqrt{\log H})$，误差至多 $2Q^{-1}\exp(-c_\delta\sqrt{\log H})$。当各行指定的首尾位对互异时，得到的 $m$ 个中心自动互异。此处量词允许 $h$ 随清单变化，每张清单都可以随 $H$ 变化。各行总计可指定数量级 $\log H$ 个十进制位。

## 具有同余约束的种子

写 $d=10^u$、$M=10^v$，其中 $u\ge0$、$v\ge1$。取 $0<\eta\le 1/10$。对任意 $s\bmod M$，在长 $C_0M^2/\eta$ 的任何实区间中都有整数 $b\equiv s\pmod M$ 和整数 $a\equiv0\pmod M$ 使 $|a-b\alpha|\le\eta$，常数 $C_0$ 绝对。事实上置 $b=s+Mt$，只需
$$\|t\alpha+s\alpha/M\|\le\eta/M.$$
二次范数给 $\|q\alpha\|\ge1/(4q)$。故任何 $T$ 个连续旋转点都是 $C/T$ 网。可取不超过 $T$ 的最大连分数分母，因相邻分母之比有界，其网格间距和网格点的位置误差都为 $O(1/T)$。取 $T\ge CM/\eta$ 即得。

## 在共同参数内保留首尾的全部组合

用 $U=19601+13860\alpha$，记 $U^j=A+B\alpha$、$\lambda=Q/U^j$。取 $J_0=[5/4,3/2]$。对每一对标签 $(p,s)$，$0\le p<d$，$0\le s<M$ 且 $10\nmid s$，安排一行，使其 $\ell/Q$ 落在第 $p$ 个等长区间并使用种子余类 $s$。行数 $m=9dM/10$，各行按任意顺序排列。令
$$S=\left\lceil\log_{10}(C d M^2/\eta)\right\rceil,\qquad r_i=iS.$$
设 $J=[L,R]$ 是上一步相位区间，长度至少 $1/(4d10^{r_{i-1}})$。置 $X=10^{r_i}$、$t=(p+1/4)/d$、$z=(p+3/4)/d$。在
$$[L(X+z)+1,\ R(X+t)-1]$$
选上述 $a,b$。此区间长度至少 $X|J|-4$，绝对常数 $C$ 足够大时有空间选择。写 $e=a-b\alpha$、$c=b+e/(2\alpha)$，$|c-b|<1$。下一步取
$$J_i=[c/(X+z),c/(X+t)]\subset J.$$
端点为正，其长度至少 $(z-t)/(2X)=1/(4dX)$，因为左端点至少 1 且 $X+t\le2X$。对每个 $\lambda\in J_i$，已取得 $t\le c/\lambda-X\le z$。归纳得闭区间 $J_m$，其内所有相位共同满足全部行。

一旦 $Q/U^j=\lambda\in J_m$，置 $u'+P\alpha=U^j(a+b\alpha)$、$I=h+r_i$、$\ell=P-10^I$。两实嵌入直接给
$$|u'-P\alpha|=U^{-j}|e|\le2\eta/Q,\qquad
\frac\ell Q=\frac c\lambda-X-\frac{e}{2\alpha\lambda U^{2j}}.$$
只要 $Q^2\ge 10d$，末项绝对值小于 $1/(4d)$。因此 $p/d<\ell/Q<(p+1)/d$，而 $k$ 的前 $u$ 位正好是 $d-1-p$ 的定长表示。若 $h\ge v$，则模 $M$
$$k\equiv-\ell\equiv-(Ba+Ab)\equiv-A s.$$
由于 $U\equiv1\pmod {10}$，$A\equiv1\pmod {10}$，乘 $-A$ 在模 $M$ 是置换且保留末位非零条件。不论最终选中的 $j$ 为何，每一前缀都有全部合法后缀。同一对前后缀只取一次，各行产出的 $k$ 自动互异。[Lean 验证精确修正项、相位区间和任意位数的后缀置换](Formal/DecimalBlocks/FixedHPhasePatterns.lean)

## 每个足够短的尺度区间都能实现相位

$\theta=\log 10/\log U$ 无理；整数幂相等与两边二次域范数不符。固定底数的对数线性形式下界给常数 $c_0>0,\kappa\ge1$ 使 $\|q\theta\|\ge c_0 q^{-\kappa}$（取 $q\log10-p\log U$，$p$ 为最近整数）。若 $q\le T<q'$ 为相邻连分数分母，则 $q'\le c_0^{-1}q^\kappa$，故任何 $T$ 个连续相位 $\{h\theta\}$ 的网格半径均为 $O(T^{-1/\kappa})$。在紧区间 $[5/4,3/2]$，$\log_U$ 的导数有固定正下界。因此每个长度 $C_1(d10^{mS})^\kappa$ 的整数区间都有 $h$ 满足 $U^{\{h\theta\}}\in J_m$，取 $j=\lfloor h\theta\rfloor$ 即得。[Matveev，两对数下界所用的一般定理](https://www.mathnet.ru/eng/im314)

更一般的可选参数为 $u,v,\eta$，只要 $\kappa(\log d+mS\log10)+O(1)\le\delta\log H$ 即可。在主结论中取 $u=v$、$\eta=\exp(-a_\delta\sqrt{\log H})$，增大 $A_\delta$ 使此约束成立即可。有意降低首尾位数和额外精度也能缩短好尺度之间距离。例如取 $u=v=\lfloor(\log_{10}\log H-\log_{10}\log\log H)/4\rfloor$、$\log(1/\eta)=\sqrt{\log H/\log\log H}$ 时，每个长度 $\exp(O(\log H/\log\log H))=H^{o(1)}$ 的区间已经足够。时间依然在 $h+O(\log H)$ 内。


## 任意指定各行后缀和命中次序

为使第 $i$ 行的后缀与预先指定值一致，只需让最终选中的 $j$ 满足 $U^j\equiv1\pmod M$。置 $P=10^{v-1}$。在 $\mathbb Z[\sqrt2]$ 内，$U=1+10z$，且
$$ (1+10z)^{10^{v-1}}\equiv1\pmod {10^v}.$$
这对任意交换环都成立。从 $w=1+10^t z'$ 作十次幂展开，一次项和二次以上的项都被 $10^{t+1}$ 整除，即可归纳。[Lean 的十次幂提升](Formal/DecimalBlocks/FixedHPhasePatterns.lean)

现在按清单逐行嵌套区间，对 $k$ 的前缀取相反的等长位置区间，对种子 $b$ 取目标后缀的负类。只需 $m$ 行，沿用 $S=\lceil\log_{10}(C d M^2/\eta)\rceil$。以 $\theta/P$ 作旋转，目标相位小区间换作 $(\log_U J_m)/P$。一旦命中，便有 $j=\lfloor h\theta\rfloor=P\lfloor h\theta/P\rfloor$，且 $Q/U^j\in J_m$。由 $\|q\theta/P\|\ge \|q\theta\|/P\gg q^{-\kappa}/P$，任意 $T$ 个连续相位组成 $O((P/T)^{1/\kappa})$ 网。故所需尺度区间长度至多
$$ C_2 P^{\kappa+1}(d10^{mS})^\kappa.$$
此时 $k\equiv-b\pmod M$，因此每一行在指定的 $I_i=h+iS$ 实现它自己要求的首尾位。令 $m=u=v=\lfloor c_\delta\sqrt{\log H}\rfloor$、$\eta=\exp(-c_\delta\sqrt{\log H})$；取 $c_\delta$ 充分小，上界不超过 $H^\delta$，证得有序清单命题。固定 $m$ 时还可让 $u,v,\log(1/\eta)$ 各自达到 $c_{\delta,m}\log H$。这些证明只用了二次范数、Pell 单位与固定两对数的线性形式，无须调用子空间定理。


## 同一结论可指定的总位数在数量级上最优

当 $\eta<1/16$，同一个 $h,I$ 至多有一个中心达到 $2\eta/Q$。否则两个不同的 $\ell$ 相减，由二次范数有 $1/(4Q)<\|(\ell-\ell')\alpha\|\le 4\eta/Q$。因而只要各行偏移事先确定且与清单内容无关，每个 $h$ 就至多实现一张有序清单。长度 $H^\delta$ 的尺度区间若要实现全部清单，必有
$$ (0.9\cdot10^{u+v})^m\le H^\delta+1.$$
即使每一行可以事后在 $L$ 个下标中任选，这一上界也只需乘 $L^m$。当 $m\asymp\sqrt{\log H}$、$L=O(\log H)$ 时，多出的 $m\log L=o(\log H)$。因此一段尺度内可任意指定的首尾总位数 $m(u+v)$ 至多为 $O(\log H)$，上面的构造达到同一数量级。[Lean 的有序清单计数](Formal/DecimalBlocks/FixedHPhasePatterns.lean)
