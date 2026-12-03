# What can algebraicity tell us about digits?

Does the decimal expansion of $\sqrt2$ contain infinitely many 7s? **This question remains open in this project.** It is a useful test of how much information survives when one passes from an algebraic equation to individual digits.

This guide selects five results from the working notes. The linked proofs are mostly in Chinese. These are research drafts awaiting independent review. No claim of priority is intended. A computation checks a finite statement, and each Lean file covers only the lemmas it states.

## 1. How many previous digits does a linear predictor need?

Fix an integer base $b\ge2$ and a real algebraic irrational $x$. Skip $s$ fractional digits and take the next $N$. Let $L_s(N)$ be the smallest order of a homogeneous linear recurrence over $\mathbb Q$ that holds throughout this word. We may choose the coefficients **after seeing the whole word** and supply the first $L_s(N)$ digits as initial values.

For each fixed $C>0$, uniformly for $0\le s\le CN$,

$$
L_s(N)=N/2+o(N).
$$

For the decimal prefix of $\sqrt2$ the error is $O(\sqrt{N\log(2N)})$. A separate finite calculation gives exactly $\lceil N/2\rceil$ for every $1\le N\le1000$.

**Proof idea.** A short recurrence gives a kernel vector in a rectangular Hankel matrix of digits. Shifting it produces many independent relations in a slightly smaller set of columns. Pigeonholing then gives a relation with small integer coefficients. After removing factors that vanish at $b$, evaluating the relation at the base gives a rational approximation too good for Ridout's theorem.

This is a useful first proof to read. It also illustrates the limitation of linear complexity. Reading the binary digits of $\sqrt2$ as decimal digits preserves every matrix and avoids 7 entirely.

[Proof](digit-hankel-rank.md) · [Several windows at once](joint-digit-hankel.md) · [Finite calculation](digit_hankel_rank.py) · [Lean lemmas on removing factors](Formal/DecimalBlocks/HankelCarry.lean)

## 2. The reciprocal of a decimal truncation numerator has a long period

Let $x>0$ be real, algebraic and irrational. Set $P_n=\lfloor10^n x\rfloor$ and remove all factors of 2 and 5 from $P_n$ to obtain $q_n$, for $n$ large enough. The repeating period of $1/q_n$ satisfies

$$
\frac{\operatorname{ord}_{q_n}(10)}{n}\longrightarrow\infty.
$$

The modulus depends on the scale. For any fixed $C$, the argument eventually excludes every relation $q_n\mid10^h-1$ with $1\le h\le Cn$. More generally it bounds common divisors with sums of a bounded number of powers of ten having small integer coefficients.

**Proof idea.** Expand the reciprocal around $x$ and group nearby powers of ten. The Subspace Theorem, applied at the real place and at 2 and 5, separates the resulting polynomial expressions from integers. The proof gives no effective starting index for a given $C$.

[Proof and sparse sums](prefix-superlinear-order.md) · [Finite examples](prefix_superlinear_order.py)

## 3. How expensive is it to copy a moving block?

Write $T=10^n$ and $\theta=\{T\sqrt2\}$. Among real algebraic numbers in $[0,1)$ of degree at most two, **distinct from** $\theta$, seek one whose first $\lfloor\lambda n\rfloor$ decimal digits agree with those of $\theta$. Use the usual expansion ending in zeros when there is a choice. Height means the largest absolute coefficient of the primitive integer minimal polynomial.

For fixed $\lambda>0$ the minimum height is $T^{h+o(1)}$, where

$$
h=\begin{cases}
\lambda/3 & 0<\lambda\le3,\\
(\lambda-1)/2 & \lambda>3.
\end{cases}
$$

Allowing $\theta$ itself caps the exponent at 1. The change of slope comes from exact polynomial relations at the true tail. The argument bounds nonzero polynomial values by amplifying linear forms in the Subspace Theorem, then uses successive minima to construct nearby roots. The note gives the general formula for any fixed base, algebraic irrational and degree bound.

[Proof and height conventions](sharp-tail-polynomial.md) · [How much can also hold on a restricted alphabet?](missing-digit-tail-bounds.md)

## 4. Explicit bounds for actual digit sums

Let $a_2(N)$ count the ones among the first $N$ binary fractional digits of $\sqrt2$, and let $S_{10}(N)$ sum its first $N$ decimal fractional digits. The notes derive

$$
a_2(N)^2\ge2.1821N\quad(N\ge16),\qquad
S_{10}(N)^2\ge19.6389N\quad(N\ge3).
$$

Squaring the digit expansion gives integer carries. Their positivity and parity force many weighted pairs of digit positions with sums in each interval. A trigonometric polynomial of degree 30 converts this constraint into a bound for the total digit mass. Rational checks certify the polynomial inequalities. Integer square roots cover the remaining short prefixes by monotonicity.

[Fourier argument](binary-sqrt2-fourier-liminf.md) · [Exact polynomial checks](binary_sqrt2_fourier_check.py) · [Small exceptions](sqrt2-prefix-exceptions.md) · [Prefix checks](sqrt2_prefix_exceptions.py)

## 5. What would settle the question about 7?

There is a test involving two specific sequences of integer carries. Here is enough notation to state precisely what is missing. For $X=\sqrt2$, set $P=1-10z$ and form the power series

$$
Y_t=\sum_{j\ge0}\{10^jX+t\}z^j,\qquad
G_t=20(X-PY_t),\qquad C_t=(G_t^2-800)/P.
$$

Use $t=0.20,0.25,0.30$. The shift is applied afresh at each position. The coefficients of $G_t$ are bounded integers and $G_t(1/10)=20X$. Define

$$
L=C_{0.30}-2C_{0.25}+C_{0.20}-2P/(1-z)^2.
$$

Define the mirror $L'$ by replacing $X$ with $-X$ and each $t$ with $1-t$ in the three carry terms.

The notes derive an equivalence. There are infinitely many 7s exactly when at least one of $L,L'$ has **unbounded coefficients**. The difficult direction rules out cancellation by combining a density calculation with an energy estimate near the endpoints of the digit interval.

For a quantitative comparison, let $K(N)$ count the 7s in the first $N$ decimal places and let $r_N$ count indices $0\le j<N$ where the larger of the two coefficients is at least $68{,}475{,}200$. The notes obtain

$$
\liminf_{N\to\infty}\left(11\frac{r_N}{N}+\frac{50}{3}\frac{K(N)}{N}\right)\ge1.
$$

A finite total number of 7s is compatible with frequent peaks above this fixed threshold. Proving unbounded growth independently would settle the original question.

[Equivalence, final section](carry-mirror-discrepancy.md) · [Integer checks](carry_reset_mirror.py) · [Joint inequality](carry-peak-tradeoff.md) · [Finite-occurrence case](carry-reset-window-floor.md)

For further directions see the [research catalogue](research-catalog.md) and [bibliography](references.md).
