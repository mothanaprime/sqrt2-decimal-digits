import DecimalBlocks.PellLagCounts

namespace DecimalBlocks.UnitWindowResolution

open PellLagCounts

/-- A width strictly below one leaves exactly two possible floor labels. -/
theorem two_floor_labels {x z : ℝ} (lo : x ≤ z) (hi : z < x + 1) :
    ⌊z⌋ = ⌊x⌋ ∨ ⌊z⌋ = ⌊x⌋ + 1 := by
  have lower := Int.floor_mono lo
  have upper : z < (⌊x⌋ : ℝ) + 2 := by
    linarith [Int.lt_floor_add_one x]
  have bound : ⌊z⌋ < ⌊x⌋ + 2 := Int.floor_lt.mpr (by exact_mod_cast upper)
  omega

/-- Written with cleared denominators, the original real embedding divided
by the absolute error is between 2NX and 30NX when X=10^(i+d). -/
theorem inner_ratio_bounds {N X U E : ℝ} (x : 0 < X)
    (u₀ : 2*X ≤ U) (u₁ : U < 3*X) (e₀ : 1 ≤ 10*N*E) (e₁ : N*E ≤ 1) :
    2*N*X*E ≤ U ∧ U < 30*N*X*E := by
  constructor
  · nlinarith only [u₀, mul_le_mul_of_nonneg_left e₁ (show 0 ≤ 2*X by positivity)]
  · nlinarith only [u₁, mul_le_mul_of_nonneg_left e₀ (show 0 ≤ 3*X by positivity)]

/-- In the chosen real embedding, dividing by a Pell unit power picks the
balanced generator precisely between these two square thresholds. -/
theorem balanced_window {u v t η : ℝ} (hu : 0 < u) (hv : 0 < v)
    (ht : 0 < t) (hη : 0 < η) :
    (Real.sqrt (u*v) ≤ u/t ∧ u/t < η*Real.sqrt (u*v)) ↔
    (t^2*v ≤ u ∧ u < (η*t)^2*v) := by
  have hs := Real.sq_sqrt (show 0 ≤ u*v by positivity)
  have hsnn := Real.sqrt_nonneg (u*v)
  rw [le_div_iff₀ ht, div_lt_iff₀ ht]
  rw [← sq_le_sq₀ (by positivity : 0 ≤ Real.sqrt (u*v)*t) hu.le,
      ← sq_lt_sq₀ hu.le (by positivity : 0 ≤ η*Real.sqrt (u*v)*t)]
  rw [mul_pow, mul_pow, mul_pow, hs]
  constructor
  · rintro ⟨a,b⟩
    constructor
    · apply (le_of_mul_le_mul_left (a := u) _ hu)
      nlinarith only [a]
    · apply (lt_of_mul_lt_mul_left (a := u) _ hu.le)
      nlinarith only [b]
  · rintro ⟨a,b⟩
    constructor
    · nlinarith only [mul_le_mul_of_nonneg_left a hu.le]
    · nlinarith only [mul_lt_mul_of_pos_left b hu]

/-- One of the two displaced rectangles works even for a reference point
on a boundary of the canonical exponent window. -/
theorem same_log_window {s r L x y w : ℝ} (hw : 0 < w) (hL : 3*w < L)
    (hs : 0 ≤ s ∧ s < 2*L) (hy : r ≤ y ∧ y ≤ r+w)
    (hx : if s ≤ L then r+2*w ≤ x ∧ x ≤ r+3*w else r-2*w ≤ x ∧ x ≤ r-w) :
    0 < s+x-y ∧ s+x-y < 2*L := by
  split at hx <;> constructor <;> linarith

/-- The embedding box controls the second coordinate in the original
integer basis, after returning to the target unit exponent. -/
theorem denominator_error {u v u₀ v₀ B Q a b : ℝ}
    (hq : u₀-v₀=2*Real.sqrt 2*Q) (hb : u-v=2*Real.sqrt 2*B)
    (hu : |u-u₀| ≤ a) (hv : |v-v₀| ≤ b) :
    2*Real.sqrt 2*|B-Q| ≤ a+b := by
  rw [← abs_of_nonneg (show 0 ≤ 2*Real.sqrt 2 by positivity), ← abs_mul]
  have he : (2*Real.sqrt 2)*(B-Q) = (u-u₀)-(v-v₀) := by linarith
  rw [he]
  exact (abs_sub (u-u₀) (v-v₀)).trans (add_le_add hu hv)

/-- With numerator a unit modulo 10 and the absolute error strictly
between R/10 and R, the immediate decimal neighbors both miss radius R. -/
theorem isolated_neighbors {u R : ℝ} {p : ℤ} (small : 11*R < 1)
    (digit : ¬(10:ℤ) ∣ p) (hit : |u-p| < R) (last : R < 10*|u-p|) :
    Near u R ∧ ¬Near (u/10) R ∧ ¬Near (10*u) R := by
  refine ⟨⟨p,hit⟩, ?_, ?_⟩
  · rintro ⟨z,hz⟩
    have h₁ := abs_lt.mp hit
    have h₂ := abs_lt.mp hz
    have ht : |(p:ℝ)-10*z| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hz' : |p-10*z| < (1:ℤ) := by exact_mod_cast ht
    apply digit
    exact ⟨z,by rw [abs_lt] at hz'; omega⟩
  · rintro ⟨z,hz⟩
    have h₁ := abs_lt.mp hit
    have h₂ := abs_lt.mp hz
    have ht : |10*(p:ℝ)-z| < 1 := abs_lt.mpr ⟨by linarith,by linarith⟩
    have hz' : |10*p-z| < (1:ℤ) := by exact_mod_cast ht
    rw [abs_lt] at hz'
    have eq : z = 10*p := by omega
    subst z
    push_cast at hz
    rw [←mul_sub,abs_mul] at hz
    norm_num at hz
    linarith

/-- The square of a norm-one element is the identity modulo an odd modulus
exactly when the element is scalar.  Here 4 is invertible because the
common repunit is odd. The real and irrational coordinates of the square
are (a²+2b²,2ab). -/
theorem scalar_iff_square {R : Type*} [CommRing R] {a b : R}
    (norm : a^2-2*b^2=1) (four : IsUnit (4:R)) :
    b=0 ↔ a^2+2*b^2=1 ∧ 2*a*b=0 := by
  constructor
  · rintro rfl
    simpa using norm
  · rintro ⟨realPart,imagPart⟩
    have rel : (4:R)*b^2=0 := by linear_combination realPart-norm
    have bn : b^2=0 := four.mul_right_eq_zero.mp rel
    have an : a^2=1 := by simpa [bn] using norm
    have twice : (2:R)*b=0 := by
      linear_combination a*imagPart-2*b*an
    apply four.mul_right_eq_zero.mp
    linear_combination 2*twice

/-- Each positive exponent has a unique position in a giant block:
this exhibits the small nonnegative offset used in the period search. -/
theorem giant_block {n s : ℕ} (hn : 0<n) (hs : 0<s) :
    ∃ j b : ℕ, 0<j ∧ b<s ∧ j*s=n+b ∧ (j-1)*s<n := by
  refine ⟨(n-1)/s+1, s-1-((n-1)%s), Nat.succ_pos _, ?_, ?_, ?_⟩
  all_goals
    have rem := Nat.mod_lt (n-1) hs
    have div := Nat.div_add_mod (n-1) s
    simp only [Nat.add_mul,one_mul,Nat.add_sub_cancel,mul_comm s ((n-1)/s)] at *
    omega

/-- At one prime-power layer, matches to one suggested class from three
rows cost one plus their pairwise coincidences. -/
theorem three_matches {G : Type*} [DecidableEq G] (x y z c : G) :
    (if x=c then 1 else 0 : ℕ) + (if y=c then 1 else 0) + (if z=c then 1 else 0) ≤
      1 + (if x=y then 1 else 0) + (if x=z then 1 else 0) + (if y=z then 1 else 0) := by
  split_ifs <;> simp_all

/-- Three half-weight matches would force at least one pair to coincide
on a sixth of the common modulus' logarithmic weight. -/
theorem three_half_impossible {W x y z xy xz yz : ℝ}
    (total : x+y+z ≤ W+xy+xz+yz)
    (hx : W ≤ 2*x) (hy : W ≤ 2*y) (hz : W ≤ 2*z)
    (hxy : 6*xy<W) (hxz : 6*xz<W) (hyz : 6*yz<W) : False := by
  linarith

end DecimalBlocks.UnitWindowResolution
