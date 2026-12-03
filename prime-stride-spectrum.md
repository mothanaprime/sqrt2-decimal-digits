# 素数公步长的时间频谱只留下零频附近的质量

取 $N=10^k$、$H=\lfloor\sqrt N\rfloor$、$r=\lfloor N^{1/10}\rfloor$、$Q=H/r$。令 $\mathcal P$ 为 $(Q/2,Q]$ 中的素数。对 $y_i=\{10^i\sqrt2\}$，记 $A_d$ 为 $0\le i<N-d$ 且 $\|y_{i+d}-y_i\|<1/N$ 的个数。以下取充分大的 $k$。以组内全部可用起点的尺度归一化，记
$$
  M_q=\frac1{rN}\sum_{1\le t<r}A_{qt},\qquad
  X_H=\frac1H+\frac{1}{NH}\sum_{1\le d<H} A_d .
$$
对任意圆周点列 $y_0,\ldots,y_{N-1}$，存在与点列无关的绝对常数 $C$，使每个 $\lambda>0$ 都有
$$
   \#\{q\in\mathcal P:M_q>C X_H+\lambda\}
        \ \ll\ \frac{Q}{r\lambda}.                                      \tag{1}
$$
故素数平均 $M_q\ll X_H+(\log Q)/r$。直接将不同素数组的滞后互不相交相加，只给出平均 $\ll (\log Q)X_H$。式 (1) 尤其在 $X_H$ 慢速趋零时更锋利。上轮抽样不等式还保证每一个 $q$ 都满足 $X_H\ll 1/r+M_q$。[单个公步长的下界与抽样](short-lag-triangles.md)

## 共同的时间频率

令 $e(v)=\exp(2\pi i v)$。每个素数的抽样核为
$$
 D_s(q\theta)=s^{-1}\sum_{t=0}^{s-1}e(qt\theta),\qquad s=2r .
$$
利用 $|1-e(v)|\ge4\|v\|$，几何级数恒等式给出 $|D_s(v)|\le\min(1,1/(2s\|v\|))$，在整数频率用上界 1。将 $\theta$ 取在 $[-1/2,1/2]$，选离 $q\theta$ 最近的整数 $m$，相等时任选。若 $m=0$，对每个 $q$ 逐项有
$$
 |D_s(q\theta)|^2\ll (1+H|\theta|)^{-2}.
$$
若 $m\ne0$，则 $0<|m|<q$，因而 $m/q$ 既约。对任意 $0<u\le1/2$，满足 $m\ne0$ 且 $\|q\theta\|\le u$ 的每个素数给出区间 $[\theta-2u/Q,\theta+2u/Q]$ 内一个不同分数。两个不同分数的行列式非零，距离至少 $1/Q^2$，因此
$$
  \#\{q\in\mathcal P:m\ne0,\ \|q\theta\|\le u\}\le 1+4Qu.              \tag{2}
$$
先取 $u=1/s$，再按 $2^j/s<\|q\theta\|\le2^{j+1}/s$ 分段。每段内核平方至多 $O(4^{-j})$，候选数至多 $1+O(2^jQ/s)$，末段在 $1/2$ 截断。这得出对**每个时间频率**一致的估计
$$
  \sum_{q\in\mathcal P:m\ne0}|D_s(q\theta)|^2\ll 1+Q/s\ll Q/r .        \tag{3}
$$
由素数定理 $|\mathcal P|\asymp Q/\log Q$。正规化后的非零分子部分平均仅为 $O((\log N)N^{-1/10})$，无须平方根的消去估计。这里的“时间频率”是对起点下标 $i$ 作 Fourier 变换后的变量。整数 $m$ 标记 $q\theta$ 靠近的整数，同数字命中的有理标签是两个不同的量。[Selberg 的素数定理证明](https://www.math.lsu.edu/~mahlburg/teaching/handouts/2014-7230/Selberg-ElemPNT1949.pdf)

## 真短弧的谱测度和可检验的窄频带

把圆分成 $N/2$ 个长 $2/N$ 的半开箱，然后再将整套网格平移 $1/N$。每个距离严格小于 $1/N$ 的点对至少在一套网格中同箱，因为连接两点的开闭短弧不可能同时越过两套边界。每个同箱点对距离严格小于 $2/N$。记 $c$ 遍历两套网格的所有箱（保留网格标识），$f_c(i)=\mathbf 1_{y_i\in c}$，在 $[0,N)$ 外置零。引入有限正测度
$$
  d\nu(\theta)=\frac1N\sum_c\left|\sum_{i=0}^{N-1} f_c(i)e(i\theta)\right|^2d\theta ,
  \qquad \nu(\mathbb R/\mathbb Z)=2 .
$$
记 $B_d=\sum_c\sum_i f_c(i)f_c(i+d)$。于是 $B_0=2N$，$d>0$ 时有 $A_d\le B_d\le2A_d^{(2/N)}$，上标表示圆周距离的半径。展开平方并用 Fourier 正交性可得
$$
 \int |D_s(q\theta)|^2d\nu(\theta)
 =\frac{B_0}{Ns}+\frac{2}{Ns^2}\sum_{t=1}^{s-1}(s-t) B_{qt}.
$$
取 $s=2r$ 保证每个 $1\le t<r$ 的权重至少 $1/(2Nr)$，因此 $M_q\le 2\int|D_{2r}(q\theta)|^2d\nu$。这个上界保留所有起点，也覆盖所有短原始命中。由 (3) 存在非负数 $R_q$ 使
$$
 M_q\le C J_H+R_q,\qquad
 J_H=\int(1+H\|\theta\|)^{-2}d\nu(\theta),\qquad
 \sum_{q\in\mathcal P} R_q\ll Q/r .                                    \tag{4}
$$
可取 $R_q=2\int_{m(q,\theta)\ne0}|D_{2r}(q\theta)|^2d\nu$。对任意 $1/H\le W\le1/2$，
$$
 J_H\le \nu([-W,W])+2(HW)^{-2}.
$$
从而对 $0<\delta<1/10$，若在无穷多尺度能证
$$
 \nu\big([-N^{\delta/2}/H,N^{\delta/2}/H]\big)\ll N^{-\delta},         \tag{5}
$$
在这些尺度就有一个素数给出 $\sum_{1\le t<r}A_{qt}/r\ll N^{1-\delta}$。实际需攻的是 $\sqrt2$ 的箱占有序列在一条靠近零的频带上的总能量。每个素数各自允许的大量非零有理频率在 (3) 中已有幂次节省。式 (5) 是充分条件，尚无针对固定平方根的证明。

## 低频项同原始短滞后密度的关系

有 $J_H\asymp X_H$。为证明这一点，对整数 $h\ge2$ 取有限加权和
$$
 G_h(\theta)=\frac1h\sum_{a=0}^{h-1}e^{-a/h}e(a\theta).
$$
几何公式中分子 $|1-e^{-1}e(h\theta)|$ 介于 $1-e^{-1}$ 与 $1+e^{-1}$，分母的平方为 $(1-e^{-1/h})^2+4e^{-1/h}\sin^2(\pi\theta)$。因此 $|G_h(\theta)|^2\asymp(1+h\|\theta\|)^{-2}$。再次展开平方，积分 $\int |G_h|^2 d\nu$ 是 $B_d/N$ 的非负加权和。在 $0\le d<h$ 权重为 $O(1/h)$，在 $0\le d\le h/2$ 权重为 $\gg1/h$。取 $h=2H$ 得到 $J_H\gg X_H$。取 $h=H$ 得到 $J_H\ll 1/H+(NH)^{-1}\sum_{d<H}A_d^{(2/N)}$（此处和式从 $d=1$ 开始）。在此前任意偏移集的半径 $2/N$ 对 $1/N$ 不等式中取全部偏移 $S=\{0,\ldots,H-1\}$，给出 $\sum_{1\le d<H} A_d^{(2/N)}\ll N+\sum_{1\le d<H} A_d$，因而 $J_H\ll X_H$。将此代入 (4)，即得 (1)。[两种半径的有限比较及其 Lean 证明](short-lag-triangles.md)

式 (4) 还允许进一步限制候选素数。预先保留任意非空 $\mathcal S\subseteq\mathcal P$，则
$$
  \min_{q\in\mathcal S}M_q\ll X_H+\frac{Q}{r|\mathcal S|}.
$$
例如 $|\mathcal S|\gg N^{3/10+\sigma}$ 时，即使它在整个素数区间的相对比例趋零，额外误差仍为 $O(N^{-\sigma})$。只要 $X_H\ll N^{-\eta}$，可在指定子族中保留指数 $\min(\sigma,\eta)$。这容许进一步对共同因子 $10^q-1$ 施加条件，而将待证的平方根输入保留在 $X_H$ 或 (5) 上。

## 一组可在观察平方根前选好的素数

可从全部 $\asymp N^{2/5}/\log N$ 个候选素数中预先只选 $r$ 个，同时对**每一种**圆周点列保证
$$
 \frac1r\sum_{q\in\mathcal S}M_q\ll X_H+\frac{\log N}{r},
 \qquad |\mathcal S|=r.                                                  \tag{6}
$$
均匀无放回选取 $r$ 个素数，(6) 以 $1-o(1)$ 的概率对所有点列同时成立。这个结论使可供尝试的公因子数目与最终要检查的单组滞后数目同阶。

暂以独立有放回方式选 $q_1,\ldots,q_r$。置
$$
 F_q(\theta)=\mathbf1_{|q\theta|\ge1/2}|D_{2r}(q\theta)|^2,\qquad
 -1/2\le\theta\le1/2.
$$
因 $2r$ 为偶数，$D_{2r}(\pm1/2)=0$，截断后 $F_q$ 仍连续。由几何和逐项求导，$F_q$ 的 Lipschitz 常数为 $O(rQ)=O(H)$。由 (3) 得到每个 $\theta$ 上 $0\le F_q\le1$、$\mathbb E F_q\ll(\log Q)/r$。使用 $e^z\le1+(e-1)z$（$0\le z\le1$）并乘上 $r$ 次独立期望，得到
$$
 \mathbb P\left(\sum_{j=1}^r F_{q_j}(\theta)>C\log N\right)\le N^{-10}
$$
对充分大的绝对常数 $C$ 成立。在相邻间距至多 $1/(Hr)$ 的频率网格上应用并集界，再用 Lipschitz 界插值，得到 $\sup_\theta r^{-1}\sum_j F_{q_j}(\theta)\ll(\log N)/r$，失败概率 $O(HrN^{-10})$。样本出现重复的概率至多 $r(r-1)/(2|\mathcal P|)=o(1)$，以互异为条件就得到上面的无放回命题。现在对每个点列的 $\nu$ 积分，使用 (4) 的零分子逐项估计，得到 (6)。整个选择无须知道 $\sqrt2$ 的任何数位。

若要求同样的非零分子核上界一致于所有频率，取任意 $q_0\in\mathcal S$、$\theta=1/q_0$，则 $F_{q_0}(\theta)=1$。因此这项更强的核要求需要 $|\mathcal S|\gg r/\log N$。这个下界仅针对频率一致的筛法。

## 平方根的有限尺度测量

数值计算用平方不等式认证 $\sqrt2-7/9$ 的前缀，并以它的轨道点作分箱。它和 $\sqrt2$ 的每个轨道点相差同一个圆周平移，所有 $A_d$ 精确相同。整数 $k$ 位箱号相等时两套网格都同箱，相邻时恰有一套同箱（箱号按 $N$ 取模）。可只维护最近 $H-1$ 个起点，精确累计 $B_d$。令
$$
 T_H=N\int |G_H|^2d\nu-\frac{2N}{H^2}\sum_{a=0}^{H-1} e^{-2a/H}
 =\frac{2}{H^2}\sum_{d=1}^{H-1}B_d\sum_{a=0}^{H-d-1}e^{-(2a+d)/H}.
$$
对角项在每个基点都一样，$T_H$ 单独量出不同起点的贡献。下表第二列为整数，末列按精确计数代入实权重后四舍五入。

| $k$ | $\sum_{1\le d<H}B_d$ | $T_H$ |
|---:|---:|---:|
| 4 | 420 | 1.615289 |
| 5 | 1,189 | 1.507308 |
| 6 | 4,045 | 1.633041 |
| 7 | 12,502 | 1.566976 |

这些值对应的低频能量约为共同对角项加 $1.5/N$ 至 $1.7/N$。一个有明确归一化的参照是均匀选取同一个 $x$。当 $d\ge k$ 时，前后两个不重叠的 $k$ 位词独立均匀，故 $\mathbb E B_d=4(N-d)/N$。当 $1\le d<k$ 时，$B_d\le2A_d^{(2/N)}$，而 $(10^d-1)10^i x$ 模 1 均匀，故 $\mathbb E B_d\le8$。由此 $\lim_{k\to\infty}\mathbb E T_H=4(1-e^{-1})^2=1.5983056\ldots$。有限观察和均匀模型都保留同一个基点的依赖。运行 `python3 -B prime_stride_spectrum.py 4 5 6 7` 可复算。$k\le4$ 的两套网格已逐个滞后用直接比较复核。[计数与加权程序](prime_stride_spectrum.py)

在上轮的反例上，低频集中确实发生。对该绝对正规、部分商有界的超越数，每个候选素数的组内短原始密度均 $\gg1/k$。于是 (4) 强制 $J_H\gg1/k$，再取充分大的固定 $C$，可知 $\nu([-C\sqrt{k}/H,C\sqrt{k}/H])\gg1/k$。要利用 (5) 攻克短原始命中，须排除这类慢速的时间频率集中。[反例的构造及游程长度界](short-lag-shallow.md)

Lean 中的 `geom_kernel_bounds`、`distinct_prime_det`、`resonance_gap`、`prime_resonance_count` 分别验证有限几何核的两个范数界、不同素数分数的非零行列式、实数上的 Farey 间隔及有限素数集在给定短区间中的计数，最后一条给出 (2) 的取整界。`even_kernel_half` 还检验了 (6) 使用的半整数频率处恰好为零。两套网格的正交展开、分层求和、随机选素数和低频能量的比较使用上面的书面证明。[Lean 源码](Formal/DecimalBlocks/PrimeStrideSpectrum.lean)
