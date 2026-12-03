# 真实平衡指数在公导子和各自素理想中的共同返回

固定 $N=10^k$、$r=\lfloor N^{1/10}\rfloor$、候选素数 $q\asymp N^{2/5}$，令 $G=10^q-1$。对一条原始内点素数行，$Q=10^i(10^{qt}-1)$、$E=i+qt$、$z=p+\sqrt2Q$、$\ell=|p^2-2Q^2|$、$\mathfrak l=(z)$、$\eta=3+2\sqrt2$，记 $\gamma=z\eta^{-m}$ 为平衡生成元。公导子上取可逆元素对可逆标量的商群，以 $R=R_q$ 表示 $[\eta]$ 的阶。每条行都有 $[\gamma]=[\eta]^{-m}$。私有剩余域则是 $\mathbb F_\ell$，在其中统计 $\eta^m$ 的实际乘法阶。本文的上界均对每个候选 $q$ 成立。

**不限制私有阶时。** 只计公导子上 $[\gamma]$ 的阶不超过 $L$ 的原行，组平均至多
$$
 O\!\left(1+\frac NR\sum_{a\mid R,\ a\le L}a\right).
$$
若 $L$ 至多为 $N$ 的固定幂，则为 $O(1+N^{3/5+o(1)}L)$。取 $L=N^{1/3}$ 给 $O(N^{14/15+o(1)})$。证明中只需要行确有平衡指数、公导子上的射影等式及原误差带，素数范数条件可以放宽。

**同时返回时。** 令 $J_q(K)$ 为那些存在同一个 $1\le b\le K$ 使 $[\gamma]^b=1\bmod G$ 且 $\eta^{bm}=1\bmod\mathfrak l$ 的原行组平均；这里的 $b$ 可以逐行选择。这等价于两处实际阶的最小公倍数不超过 $K$。若 $K$ 至多为 $N$ 的固定幂，则
$$
 J_q(K)\ll 1+\frac{N^{1+o(1)}K^2}{rR_q}
          \ll 1+N^{1/2+o(1)}K^2.
$$
例如 $K=N^{1/20}$ 时，每个 $q$ 的组平均至多 $N^{3/5+o(1)}$。这个例子超过仅用公共阶的 $N^{13/20+o(1)}$。$K$ 较大时应同时取前一公共界或只计私有阶的界。[只计私有阶并选择步长](prime-window-private-unit-order.md)

**计数。** 原误差带给 $1\le m\le C N$ 且 $m=\lambda(E+k)+O(1)$，$\lambda=\log 10/\log(\eta^2)>0$。因此每个固定标签中每个 $m$ 至多对应常数条行。一个公阶 $a\mid R$ 迫使 $R/a\mid m$，所以至多有 $CN a/R$ 个这样的 $m$。若 $R>CNL$，这些行为空；否则多项式大小的 $R$ 满足 $\tau(R)=N^{o(1)}$。另有 $R\gg q$，因为 $\eta^R$ 的非零根号系数必须被 $G$ 整除。[平衡指数定位](unit-window-agreement.md) · [公模阶与 Pell 系数](prime-window-joint-periods.md)

共同返回时，先舍每个标签至多 $O(1)$ 条早行，以使其余行在全表的素数范数两两不同。对固定 $m,b$，非零整数 $\operatorname{Nm}(\eta^{bm}-1)$ 的对数绝对值为 $O(bm)$；每个实际素数的对数大小 $\asymp m$，所以这个桶至多有 $O(b)$ 条晚行。另一方面必须 $R\mid bm$，可用 $m$ 的数目至多 $CN\gcd(R,b)/R$。又
$$
 \sum_{b\le K} b\gcd(R,b)\le K\sum_{g\mid R}g\lfloor K/g\rfloor\le K^2\tau(R),
$$
第一步将每个最大公因数用全部公共约数之和上界。相乘、求和并除以 $r-1$ 即得所述估计。若 $R>CNK$，共同返回的行为空，所以用到约数估计时 $R$ 的确只有多项式大小。[素数范数互异](unit-window-lifts.md) · [各桶的私有素数容量](prime-window-private-unit-order.md)

还可以逐行读出公共阶对素数本身的限制。记 $T=\operatorname{ord}_{\mathfrak l}(\eta)$。因为 $\eta=(1+\sqrt2)^2$，有 $T\mid(\ell-1)/2$。又因共轭将 $\eta$ 变为 $\eta^{-1}$，$\mathfrak l\mid(\eta^T-1)$ 也迫使另一个共轭素理想整除同一个数。于是 $\ell^2\le|\operatorname{Nm}(\eta^T-1)|\le \eta^T$，结合 $\log_\eta\ell=2m-O(k)$ 得 $T\ge4m-O(k)$。在任何共同返回上，$\operatorname{lcm}(R,T)\mid bm$。因此对 $D=\gcd(R,(\ell-1)/2)$ 有
$$
      D\ge\gcd(R,T)\ge RT/(bm)\ge (4-o(1))R/b,\qquad
      \ell\equiv1\pmod{2D}.
$$
余项对全部原行一致，因为 $m\gg q\gg k$。这条必要条件将两个约化中的阶与该行**实际素数**的等差类直接联系起来。[共轭处的整除与单位阶](prime-window-private-unit-order.md)

**每个返回次数指定别的目标也可计数。** 对同一 $q$ 和每个 $b\le K$ 可任意指定一个公共射影类 $C_{q,b}$。对于每个 $m,b$ 还可指定一对非零有理整数 $x,y$，允许依赖 $q,m,b$，满足 $\log\max(2,|x|,|y|)\ll bm$。只计同时有
$$
       [\gamma]^b=C_{q,b}\pmod G,\qquad y\eta^{bm}=x\pmod{\mathfrak l}.
$$
公共目标在 $\langle[\eta]\rangle$ 之外时没有行，否则令目标为 $[\eta]^{-a}$，便须有 $bm\equiv a\bmod R$。每个 $b$ 至多容纳 $1+CN\gcd(R,b)/R$ 个指数。私有条件仍把素数范数限制为非零整数 $\operatorname{Nm}(y\eta^{bm}-x)$ 的因子；该数在 $bm>0$ 时非零，因为 $\eta^{bm}$ 为无理数。其对数绝对值是 $O(bm)$。若 $R>CNK$ 则每个 $b$ 至多容纳一个 $m$，否则使用前述约数界。由此组平均为
$$
 O\!\left(1+\frac{K^2}r+\frac{N^{1+o(1)}K^2}{rR_q}\right).
$$
目标可事后选定，但公模上同一 $q,b$ 必须共用一个类，私有模上的有理目标也须在同一个 $q,m,b$ 桶内共用。允许每一个素数自由指定目标会消除桶容量的限制。

[Lean 的公模余类与指数整除](Formal/DecimalBlocks/PrimeWindowCommonReturn.lean) · [Lean 的实际素数桶计数](Formal/DecimalBlocks/PrimeWindowPrivateUnitOrder.lean)
