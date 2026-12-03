import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowScaleRidout

/-- Passing to the slope at the fixed algebraic number divides the phase
error by precisely the decimal shift. -/
theorem slope_error (α a : ℝ) {b : ℝ} (hb : 0<b) (i : ℕ) :
    |α-a/(10^i*b)|=|(10:ℝ)^i*α-a/b|/10^i := by
  have ht : 0<(10:ℝ)^i := by positivity
  rw [←abs_of_pos ht, ←abs_div]
  congr 1
  field_simp
  ring

/-- Liouville controls the logarithmic height even when reduction has
cancelled arbitrarily many factors of ten. -/
theorem reduced_height_band {i L B d T e : ℝ} (start : 0 ≤ i)
    (budget : B ≤ L) (liouville : i+L ≤ d*T+e) :
    i+B ≤ d*T+e ∧ L ≤ d*T+e := by
  constructor <;> linarith

/-- One fixed choice of archimedean and finite-place weights covers an
entire multiplicative shell of logarithmic heights. Here r is L/V and
w is the capped loss at the two finite places. -/
theorem shell_weights {V u L i B c lam r w eps : ℝ}
    (vpos : 0<V) (lo : V ≤ u) (hi : u ≤ lam*V)
    (radius : L=r*V) (height : u=i+B) (start : 0 ≤ i)
    (budget : B ≤ c*L) (cr : 0 ≤ c*r) (cap : w=min 1 (c*r))
    (positive : 0 ≤ w+eps) (saving : (w+eps)*lam ≤ (1-c)*r) :
    (1-w)*u ≤ i ∧ (w+eps)*u ≤ L-B := by
  constructor
  · rw [cap]
    rcases le_total 1 (c*r) with full | part
    · simpa [min_eq_left full] using start
    · rw [min_eq_right part]
      have h := mul_le_mul_of_nonneg_left lo cr
      rw [radius] at budget
      linarith [show c*r*V=c*(r*V) by ring,
        show (1-c*r)*u=u-c*r*u by ring]
  · calc
      (w+eps)*u  ≤  (w+eps)*(lam*V) := mul_le_mul_of_nonneg_left hi positive
      _ = ((w+eps)*lam)*V := by ring
      _  ≤  ((1-c)*r)*V := mul_le_mul_of_nonneg_right saving vpos.le
      _ = L-c*L := by rw [radius]; ring
      _  ≤  L-B := by linarith

/-- On one rational line and in one height shell, the ratio of two
decimal scales is bounded independently of the shell. -/
theorem same_line_scale_span {n₁ n₂ u₁ u₂ T D lam h : ℝ}
    (hp : 0<h) (hd : 0 ≤ D) (small : u₁ ≤ lam*(h*n₁))
    (large : h*n₂ ≤ u₂) (lower : T ≤ u₁) (upper : u₂ ≤ D*T) :
    n₂ ≤ D*lam*n₁ := by
  apply (mul_le_mul_left hp).mp
  calc
    h*n₂  ≤  u₂ := large
    _  ≤  D*T := upper
    _  ≤  D*u₁ := mul_le_mul_of_nonneg_left lower hd
    _  ≤  D*(lam*(h*n₁)) := mul_le_mul_of_nonneg_left small hd
    _ = h*(D*lam*n₁) := by ring

/-- With u=1+sqrt(2) and x=u^N, the Pell denominator at exponent
N+1 meets the critical height and gives a strict approximation. -/
theorem endpoint_bounds {x u q : ℝ} (hx : 1<x) (hu : 2<u)
    (den : (u^2+1)*x*q=u^2*x^2+1) :
    x/u<q ∧ q<x ∧ 1/(u*x*q)<1/x^2 := by
  have xp : 0<x := by linarith
  have up : 0<u := by linarith
  have pos : 0<(u^2+1)*x := by positivity
  have xx : 1<x^2 := by nlinarith [sq_nonneg (x-1)]
  have fu : 0<u^2-1 := by nlinarith [sq_nonneg (u-2)]
  have lower : x/2<q := by
    apply (mul_lt_mul_left pos).mp
    rw [den]
    nlinarith [mul_pos fu (sq_pos_of_pos xp)]
  have lo := lt_trans (div_lt_div_of_pos_left xp (by norm_num : (0:ℝ)<2) hu) lower
  have hi : q<x := by
    apply (mul_lt_mul_left pos).mp
    rw [den]
    nlinarith
  have qpos := (div_pos xp up).trans lo
  have step := (div_lt_iff₀ up).mp lo
  have product : x^2<u*x*q := by
    simpa [pow_two, mul_comm, mul_assoc, mul_left_comm] using mul_lt_mul_of_pos_left step xp
  exact ⟨lo, hi, div_lt_div_of_pos_left (by norm_num) (by positivity) product⟩

private theorem pell_embeddings (n : ℕ) : ∃ p q : ℤ,
    (p:ℝ)+q*Real.sqrt 2=(1+Real.sqrt 2)^n ∧
    (p:ℝ)-q*Real.sqrt 2=(1-Real.sqrt 2)^n := by
  induction n with
  | zero => exact ⟨1, 0, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨p,q,hp,hm⟩ := ih
    refine ⟨p+2*q,p+q,?_,?_⟩
    · push_cast
      rw [pow_succ, ←hp]
      linear_combination -(q:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
    · push_cast
      rw [pow_succ, ←hm]
      linear_combination -(q:ℝ)*Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

/-- The endpoint counterexample supplies actual integer witnesses for
every positive even horizon, in particular for every 10^k with k>0. -/
theorem endpoint_pell_pair {N : ℕ} (hn : 0<N) (evenN : Even N) :
    let X : ℝ := (1+Real.sqrt 2)^N
    ∃ p q : ℤ, 0<q ∧ (q:ℝ)<X ∧ |Real.sqrt 2-(p:ℝ)/q|<1/X^2 := by
  let u := 1+Real.sqrt 2
  let X := u^N
  change ∃ p q : ℤ, 0<q ∧ (q:ℝ)<X ∧ |Real.sqrt 2-(p:ℝ)/q|<1/X^2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have hu : 2<u := by
    dsimp [u]
    nlinarith [Real.sqrt_nonneg 2]
  have hx : 1<X := one_lt_pow₀ (by linarith : 1<u) hn.ne'
  obtain ⟨p,q,hp,hm⟩ := pell_embeddings (N+1)
  have realPos : (p:ℝ)+q*Real.sqrt 2=u*X := by simpa [u,X,pow_succ',mul_comm] using hp
  have norm : (u*X)*((p:ℝ)-q*Real.sqrt 2)= -1 := by
    rw [hm, show u*X=u^(N+1) from (pow_succ' u N).symm, ←mul_pow]
    rw [show u*(1-Real.sqrt 2) = -1 by dsimp [u]; nlinarith, pow_succ, evenN.neg_one_pow]
    norm_num
  have basis : u^2+1=2*Real.sqrt 2*u := by dsimp [u]; nlinarith
  have den : (u^2+1)*X*q=u^2*X^2+1 := by
    rw [basis]
    linear_combination (u*X)*realPos - norm
  obtain ⟨lo,hi,err⟩ := endpoint_bounds hx hu den
  have up : 0<u := by linarith
  have xp : 0<X := by linarith
  have qp := (div_pos xp up).trans lo
  have prod : 0<u*X*q := mul_pos (mul_pos up xp) qp
  have ex : Real.sqrt 2-(p:ℝ)/q=1/(u*X*q) := by
    apply (eq_div_iff prod.ne').mpr
    rw [sub_mul, show u*X*(q:ℝ)=(q:ℝ)*(u*X) by ring,
      ←mul_assoc ((p:ℝ)/q) (q:ℝ) (u*X), div_mul_cancel₀ _ qp.ne']
    linear_combination -norm
  exact ⟨p,q,by exact_mod_cast qp,hi,by rw [ex,abs_of_pos (one_div_pos.mpr prod)]; exact err⟩

end DecimalBlocks.PrimeWindowScaleRidout
