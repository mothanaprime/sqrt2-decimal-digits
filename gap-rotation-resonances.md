# Pell 近整分母的带符号数字与短旋转窗口

取 $D=10^N$。在长度比 $D$ 略短的连续乘数窗口中，妨碍旋转点采样的 Fourier 频率同时满足 $|q|/D\le R$ 和 $D\|q\sqrt2\|\le R$。本页给出对所有这类频率一致的衰减，允许 $R$ 随 $N$ 增长。写 $\|y\|$ 为实数到整数的距离，所有对数均为自然对数。

**定理。** 固定整数 $B\ge2$ 和 $d\ge1$。设 $q$ 为非零整数，$2\le R\le\exp(\sqrt N)$，且
$$ |q|\le RD,\qquad \|q\sqrt2\|\le R/D. $$
令 $m=\lfloor\log_B D\rfloor$。对充分大的 $N$，有
$$
 \#\{1\le j\le m:\|dq/B^j\|>1/[2(B+1)]\}
 \gg_{B,d}\frac{\log N}{\log\log N}. \tag{1}
$$
因而 $\prod_{j=1}^m |\cos(\pi dq/B^j)|\le \exp(-c_{B,d}\log N/\log\log N)$。常数可有效计算。允许在积中移去不超过式 (1) 下界一半的任意多个指标。应用到可以独立填入 0、2 的十进制偶数位置时取 $B=100,d=2$。比较两个相邻十进制相位时也可取 $d=18$。

## 换成带符号的短展开

换号后设 $q>0$，令 $p$ 为距 $q\sqrt2$ 最近的整数。$p^2-2q^2$ 为非零整数，故 $q\gg D/R$，并有 $1\le |p^2-2q^2|\ll R^2$。设 $Q=dq$。令 $r_j$ 是距 $Q/B^j$ 最近的整数（平局任选），$r_0=Q$。带符号数字 $c_j=r_{j-1}-Br_j$ 满足
$$ Q=r_m B^m+\sum_{j=1}^m c_j B^{j-1},\qquad |c_j|\le (B+1)/2,\qquad |r_m|\ll_{B,d} R. $$
若相邻两步的距离都至多 $1/[2(B+1)]$，则整数 $c_j$ 的绝对值至多 $1/2$，故 $c_j=0$。记 (1) 左侧为 $t$。去掉零项后，展开可写成 $Q=\sum_{i=1}^s d_i B^{e_i}$，指数严格递减，$s\le2t+1$，其中仅顶项的系数可能依赖 $R$。

定义 $S_i=\sum_{k=1}^i d_kB^{e_k}$。望远镜相消给出 $S_i=B^{e_i}r_{e_i}$。最高系数即 $r_{e_1}$，它是非负数的最近整数，又由最高项的定义非零，所以 $r_{e_1}\ge1$，$Q\ge B^{e_1}/2$。对 $i>1$ 更有 $Q/B^{e_i}\ge B/2\ge1$，故每个前缀 $S_i$ 都严格为正，包括最近整数出现平局的情形。各低位系数的绝对值被 $(B+1)/2$ 控制。等比求和给出
$$ Q\ll_{B,d} RB^{e_1},\qquad |Q-S_i|\ll_B B^{e_{i+1}}\quad(i<s). $$
由 $q\gg D/R$ 和 $\log R\le\sqrt N$ 可得 $e_1\gg_B N$。再由 $|Q-S_i|\le B^{e_i}/2$，正整数 $S_i/B^{e_i}$ 至多为 $O_{B,d}(R B^{e_1-e_i})$。

## Pell 单位归约与三对数界

设 $u=3+2\sqrt2$，$\theta=p+q\sqrt2$，共轭为 $\theta'=p-q\sqrt2$。取整数 $a$ 使
$$ \sqrt{|\theta\theta'|}\le \gamma=\theta u^{-a}<u\sqrt{|\theta\theta'|}. $$
因 $u$ 为范数一的代数整数单位，$\gamma\in\mathbb Z[\sqrt2]$。它的两个实共轭绝对值都是 $O(R)$，对数 Weil 高度 $h(\gamma)\ll\log(2R)$。由 $q\gg D/R$、$R\le\exp(\sqrt N)$，有 $0<a\ll N$。此外 $\theta-\theta'=(2\sqrt2/d)Q$，$|\theta'|\ll R^2/q$。

对每个 $i$ 取正代数数
$$
 Y_i=\frac{(2\sqrt2/d)S_i}{\theta}
   =\left(\frac{2\sqrt2}{d\gamma}\frac{S_i}{B^{e_i}}\right)B^{e_i}u^{-a}.
$$
若 $Y_i=1$，取域迹便有 $2p=0$，与 $p>0$ 矛盾。括号内因子的对数高度，以及其实对数的绝对值，均为 $O_{B,d}(\log(2R)+e_1-e_i)$，其中对数绝对值也可用数域次数乘以高度控制。对这三个正实代数数使用 Matveev 乘法型线性对数下界（为 1 或指数为 0 的项删去），得到
$$ -\log|1-Y_i|\ll_{B,d}\log(2N)\,[\log(2R)+e_1-e_i].\tag{2} $$
三个数所在域的次数为 2，$B,u$ 的高度固定，最大指数为 $O(N)$。这一用法让近整分母的 Pell 范数随 $N$ 变化。[Matveev 原文](https://www.mathnet.ru/eng/im314) · [Bugeaud、Mignotte、Siksek 的乘法型定理 9.4](https://annals.math.princeton.edu/wp-content/uploads/annals-v163-n3-p05.pdf#page=21)

另一方面，$i<s$ 时
$$ |1-Y_i|\ll_{B,d}\frac{B^{e_{i+1}}+R^2/q}{q}. $$
这里 $R^2/q=o(1)$，故 $-\log|1-Y_i|\ge(e_1-e_{i+1})\log B-O_{B,d}(1)$。末项 $S_s=Q$ 满足更强的不等式 $|1-Y_s|=|\theta'/\theta|\ll R^2/q^2\ll 1/q$。置 $e_{s+1}=0$，上面的对数下界也就对 $i=s$ 成立。迭代 (2) 得
$$ e_1+\log(2R)\le [C_{B,d}\log(2N)]^s\log(2R). $$
由于 $e_1\gg N$ 而 $\log(2R)\ll\sqrt N$，这迫使 $s\gg\log N/\log\log N$。结合 $s\le 2t+1$ 得 (1)。在固定 Fibonacci 等线性递推数列上，用线性对数逐段限制数字间距已有先例。这里须对一整族变化的 $\gamma$ 和 Fourier 频率 $q$ 同时成立。[Bugeaud、Cipu、Mignotte 关于递推数列的原文](https://irma.math.unistra.fr/~bugeaud/travaux/Ribfinal1.pdf)

## 从衰减到缩短整个旋转窗口

以 $B=100,d=2$ 为例。将 $\sqrt2$ 的旋转写成格
$$ \Lambda_D=\{(k/D,D(k\sqrt2-l)): k,l\in\mathbb Z\},\qquad
 \Lambda_D^*=\{(D(p-q\sqrt2),q/D):p,q\in\mathbb Z\}. $$
它的协体积为 1。所有这些对偶格的非零点都与原点相隔一个绝对常数，因为当 $q\ne0$ 时 $|q|\,|p-q\sqrt2|\gg1$，而 $q=0,p\ne0$ 时第一坐标至少为 $D$。于是边长 $O(R)$ 的方块中至多有 $O(R^2)$ 个对偶格点。

从长度 $N$ 的所有十进制词中，取偶位置独立写 0 或 2、其余写 0，令 $x_w=0.w$。对每个词，$[x_w,x_w+1/(35D))\subset X_N$。竖直平移量 $Dx_w$ 的均匀离散平均在对偶点 $(D(p-q\sqrt2),q/D)$ 处给出 Fourier 系数，模恰为 (1) 对应的余弦乘积。

取固定非负光滑函数 $f,g$，积分各为 1，支集分别紧含于 $(0,1)$、$(0,1/35)$。对 $f(x/\epsilon)g(y)/\epsilon$ 计算任意平移的格点和，再对 $w$ 的竖直平移取平均。Poisson 求和的零频为 1。令 $H=\log N/\log\log N$、$\epsilon=\exp(-c' H)$、$R=\epsilon^{-2}$。低频误差至多 $O(R^2\exp(-cH))$。剩余部分由光滑性及格点分离，对任意固定整数 $A>4$ 至多
$$ O_A\big(\epsilon^{-A}R^{2-A}\big)=O_A(\epsilon^{A-4}). $$
取足够小的 $c'>0$，两者之和为 $o(1)$，且对平移一致。因此每个长度为 $\lceil D\epsilon\rceil$ 的乘数整数区间都含有命中 $X_N$ 的乘数。所得长度比先前的 $O(D)$ 小一个趋零因子，尚未取得 $O(D^{1-\delta})$。对完整词库和第 35 倍的计数，可用真实安全路径上的三位替换和双频估计。[短窗口计数和逐格定理](short-window-avoidance-law.md) · [原连续乘数计数](finite-avoidance-multiplier-count.md)

### 可直接用于其他数字和字串的闭路判据

固定整数进制 $b\ge2$，对 $T_b(x)=\{bx\}$ 给定一步允许的有限个有理半开区间 $S$。前 $N$ 步都允许的集合记为 $E_N=\bigcap_{i=0}^{N-1}T_b^{-i}S$。有限多个整数倍在指定位置规避指定有限字串，可通过有限区间相交写成这种一步条件。用端点、$b$ 个线性分支与所有端点的前向轨道作分割，得到一个有限 Markov 图。

设某个正长度安全原子 $J$ 有两条不同的等长返回路径，且中间各步均安全，令长度为 $L$。这可以由含有分支的强连通分量检测：选分支点的两条不同首边各自返回该点，将两条闭路径分别重复至同长。取 $T_b^L$ 的逆支，作用在 $J$ 上为 $y\mapsto(a+y)/b^L$ 和 $y\mapsto(a'+y)/b^L$，其中 $a\ne a'$。否则同一个内部点的同一原像会在某步进入两个不同原子。反复任选这两条路，得到 $2^k$ 个互不相交的安全区间，各宽 $|J|b^{-Lk}$。令 $k=\lceil N/L\rceil$，这些区间都包含在 $E_N$ 中。

上面的取样论证取 $D=b^{Lk}$、$B=b^L$、$d=|a-a'|$ 即可沿用。三对数证明只使用 $\log D\asymp N$。对任何固定实二次无理旋转 $\alpha$，每一段长度
$$ O_{\alpha,b,S}\!\left(b^N\exp[-c_{\alpha,b,S}\log N/\log\log N]\right) $$
的连续乘数至少命中一次 $E_N$（这里取一个足够大的隐常数）。例如在十进制中规避一个给定词，从其首位以外选两个数字，即可产生两条任意拼接且持续规避的分支。涉及多个倍数的条件须检查同一安全区间上的实际返回。此推论比较连续乘数，固定乘数的十进移位仍是另一个问题。

## 一个固定坏逼近旋转的反例

设 $T(x)=\{10x\}$。这里还有一个对任意无理旋转都适用的下界。对每个 $N\ge1$ 精确地有
$$
 T^N X_N=[0,7/34)\cup[3/11,11/32)\cup[20/33,23/34)\cup[16/17,1).
$$
事实上，所有前 $N$ 步均安全，故 $T^N X_N\subseteq T X_1$。用[精确安全分割](Formal/DecimalBlocks/AvoidanceMassRecurrence.lean)的 12 个半开区间求像，所得并集恰为式中的四段，分别已经是编号 0、3、8、11（从零计）的单个区间的像。每个这样的区间的像又包含它自身。在同一安全区间内反复取逆像，就能把其中任一点向前补齐到任何给定的长度。这证明了反向包含。

记 $G_N(\alpha)$ 为每段连续乘数都命中一次所需的最短长度，$\delta=\|10^N\alpha\|>0$。上述集合的补中有开弧 $(23/34,16/17)$，长度 $g=9/34$。$K=\lceil g/\delta\rceil$ 个连续点以有向步长 $\pm\delta$ 移动，总跨度至多 $(K-1)\delta<g$。由 $10^N\alpha$ 的无理旋转稠密，可以选择一个真实整数起点，使其后这 $K$ 个投影全部落在该弧内。于是
$$ G_N(\alpha)\ge 1+\left\lceil\frac9{34\|10^N\alpha\|}\right\rceil. $$
先前测度下界与现在的逐个旋转下界可以取最大值。

取项目中已明确构造的固定数 $v=10^{-2}+\sum_{j\ge0}10^{-r_j}$，$r_0=4,r_{j+1}=2r_j+1$。它的所有部分商有界，因而对每个 $N$ 有 $G_N(v)\ll_v10^N$。但在 $N=r_j$、$D=10^N$ 时，$\|Dv\|=(1+o(1))/(10D)$，首项来自 $r_{j+1}$，其余项为 $o(1/D)$。故
$$ \limsup_{N\to\infty}G_N(v)/10^N\ge45/17 . $$
因此对这个固定的坏逼近数，原先 $O(10^N)$ 的一般上界在无穷多个尺度上达到其量级。实二次旋转则全尺度都有前文的趋零节省。[固定坏逼近数的连分数折叠证明](badly-approximable-tail.md)

## 适用范围与形式化

对每个固定实二次无理旋转角 $\alpha$，同一证明成立，常数可以依赖 $\alpha$。令 $A>0$ 为其本原最小多项式的首项系数，取 $\theta=A(p-q\alpha')$，则它是代数整数，其共轭 $A(p-q\alpha)$ 很小。若有需要，整体取相反数使 $\theta>0$，并给 $A(\alpha-\alpha')$ 取相应的符号。两共轭之差等于 $Aq(\alpha-\alpha')$（带上述符号），其范数绝对值为 $O_\alpha(R^2)$。用该实二次数域中一个正的范数一非平凡单位作同样归约。比较用的 $Y_i=1$ 会迫使 $\theta$ 为域迹零的元素，但 $|\theta|\asymp_\alpha q$、$|\theta'|\ll_\alpha R/D$，对大 $N$ 不可能。

[Lean 模块](Formal/DecimalBlocks/PellResonanceDigits.lean)核对相邻最近整数的小误差强制相容、带符号数字的完整望远镜恒等式、Pell 主项与任何前缀间的非零性、三对数间距不等式的有限迭代，以及四个自环的精确区间像。Matveev 定理、实二次单位、平滑函数的 Poisson 求和及其渐近估计采用本页书面证明。
