# How much structure can the digits of an algebraic number have?

[Two-page proof (PDF)](manuscript/linear-complexity.pdf) · [Selected results](RESULTS.md) · [Reproduce the checks](REPRODUCING.md) · [中文导读](START.zh.md)

**Does 7 occur infinitely often in the decimal expansion of $\sqrt{2}$? This project has not settled that question.** Along the way, we obtained several results about what a long digit block can encode. The first three below hold across all sufficiently large scales, with no assumption of normality.

Working notes by **mothanaprime**, December 2026. These AI-assisted arguments have not been peer reviewed. Independent checks, corrections and references to prior results are welcome.

## Three results worth reading first

### 1. An exact linear fit needs about half the block as initial data

Take any real algebraic irrational in any fixed integer base. Read $N$ digits after skipping at most $CN$ digits, for fixed $C$. Fit a homogeneous linear recurrence over the rationals. You may see the **entire block** before choosing the coefficients, with no bound on their size.

The shortest order is $N/2+o(N)$, uniformly over those starting positions. Requiring one recurrence to fit $t$ disjoint blocks of length $N$, with separate initial data and fixed $t$, changes the answer to

$$
\frac{t}{t+1}N+o(N).
$$

Thus one, two and three blocks cost asymptotic fractions $1/2$, $2/3$ and $3/4$. Counting unknowns suggests these fractions. The proof has to rule out hidden dependencies among overlapping digit windows. A key step strips factors of $X-b$ from a relation that would disappear when evaluated at the base $b$.

[Two-page proof for one block](manuscript/linear-complexity.pdf) · [TeX](manuscript/linear-complexity.tex) · [Multiple blocks](joint-digit-hankel.md) · [Lean factor-removal lemmas](Formal/DecimalBlocks/HankelCarry.lean)

### 2. Copying the digits of a moving quadratic irrational has a sharp change of cost

Skip $n$ digits of $\sqrt{2}$ and let $\theta$ be the remaining fractional tail. How small can a **different** algebraic number of degree at most two be in polynomial height if it copies the next $\lfloor\lambda n\rfloor$ digits exactly?

For fixed $\lambda>0$, the least height is $10^{(h+o(1))n}$, where height is the largest absolute coefficient of the primitive minimal polynomial and

$$
h=\begin{cases}
\lambda/3 & \lambda\le3,\\
(\lambda-1)/2 & \lambda>3.
\end{cases}
$$

At $3n$ copied digits the necessary height reaches the scale $10^n$ of the true tail. At $5n$ it reaches $10^{2n}$. Allowing the true tail itself caps the exponent at one. The proof gives both a lower bound and constructions at the matching exponent.

[General degree formula and proof](sharp-tail-polynomial.md)

### 3. Reciprocals of truncation numerators have superlinear periods

For any positive algebraic irrational $x$, write $P_n=\lfloor10^nx\rfloor$. The repeating part of the decimal expansion of $1/P_n$ has length growing faster than **every fixed multiple of $n$**. Equivalently, after stripping factors of 2 and 5 from $P_n$, the remaining modulus eventually divides none of $10^h-1$ for $1\le h\le Cn$, for each fixed $C$.

The argument also controls sparse sums of powers of ten. It gives no practical cutoff for a specified $C$.

[Proof and stronger common-divisor bound](prefix-superlinear-order.md)

## What this tells us about the original digits

There are explicit bounds for actual prefixes. If $A(N)$ counts binary ones and $S(N)$ sums decimal digits of $\sqrt2$, the notes give $A(N)^2\ge2.1821N$ for $N\ge16$ and $S(N)^2\ge19.6389N$ for $N\ge3$. See the [Fourier certificate](binary-sqrt2-fourier-liminf.md) and [finite exceptions](sqrt2-prefix-exceptions.md).

A crucial limitation is easy to see. Read the binary digits of $\sqrt2$ as decimal digits. Every rational recurrence is preserved, yet 7 never appears. To detect one specified digit, a separate argument uses the exact square identity. It reduces infinitely many 7s to unbounded coefficients in at least one of two explicit carry series. **Proving this growth remains open here.** [Definitions, proof links and quantitative bounds](RESULTS.md)

## Reading and checking the archive

- [Research catalogue](research-catalog.md) indexes the Chinese working notes, including conditional arguments, counterexamples, finite searches and earlier versions. The number of notes does not count independent theorems.
- [References](references.md) and [longer Chinese overview](OVERVIEW.zh.md) give context. Earlier notes may be superseded by later ones.
- [Reproduction guide](REPRODUCING.md) lists commands actually run. [Lean sources](Formal/DecimalBlocks.lean) verify selected statements. The full arguments above still require mathematical review.
- A separate English [working manuscript](manuscript/uniform-tuples.pdf) ([TeX](manuscript/uniform-tuples.tex)) studies uniform Diophantine tuples and prime decimal shifts.

**Provenance.** OpenAI Codex assisted substantially with conjectures, proof development, writing, computation and Lean formalization. AI cross-checks can share mistakes. No claim of priority or independent human verification is made. When referring to a result please identify the note, statement and repository revision. Reports of gaps are especially useful when they specify the first disputed implication.
