import Mathlib.Algebra.Order.BigOperators.Expect
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowEndpointLabels

open scoped BigOperators

/-- Dyadic moments of a nonnegative function dominate powers of its mean. -/
theorem dyadic_moment {G : Type*} [Fintype G] [Nonempty G] (m : ℕ)
    (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, f x)^(2^m) ≤ 𝔼 x, (f x)^(2^m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hs (g : G → ℝ) : (𝔼 x, g x)^2 ≤ 𝔼 x, (g x)^2 := by
      simpa [Fintype.expect_const] using
        Finset.expect_mul_sq_le_sq_mul_sq Finset.univ g (fun _ => (1:ℝ))
    have havg : 0 ≤ 𝔼 x, f x := Finset.expect_nonneg (fun x _ => hf x)
    simp only [pow_succ 2 m, pow_mul]
    exact le_trans (pow_le_pow_left₀ (pow_nonneg havg _) ih 2)
      (hs (fun x => (f x)^(2^m)))

/-- The normalized count with all modular cube directions allowed. -/
noncomputable def cubeAverage {G : Type*} [Fintype G] [AddCommGroup G] :
    ℕ → (G → ℝ) → ℝ
  | 0, f => 𝔼 x, f x
  | m+1, f => 𝔼 h, cubeAverage m (fun x => f x*f (x+h))

/-- The density lower bound used before deleting coincident vertices. -/
theorem density_le_cubeAverage {G : Type*} [Fintype G] [AddCommGroup G]
    (m : ℕ) (f : G → ℝ) (hf : ∀ x, 0 ≤ f x) :
    (𝔼 x, f x)^(2^m) ≤ cubeAverage m f := by
  induction m generalizing f with
  | zero => simp [cubeAverage]
  | succ m ih =>
    let g : G → ℝ := fun h => 𝔼 x, f x*f (x+h)
    have hg : ∀ h, 0 ≤ g h := fun h => Finset.expect_nonneg
      (fun x _ => mul_nonneg (hf x) (hf (x+h)))
    have corr : (𝔼 h, g h) = (𝔼 x, f x)^2 := by
      dsimp only [g]
      rw [Finset.expect_comm]
      have shift (x : G) : (𝔼 h, f (x+h)) = 𝔼 h, f h :=
        Fintype.expect_equiv (Equiv.addLeft x) _ f (fun _ => rfl)
      simp_rw [← Finset.mul_expect, shift, ← Finset.expect_mul]
      ring
    calc
      (𝔼 x, f x)^(2^(m+1)) = (𝔼 h, g h)^(2^m) := by
        rw [corr, ← pow_mul, pow_succ, Nat.mul_comm 2]
      _ ≤ 𝔼 h, (g h)^(2^m) := dyadic_moment m g hg
      _ ≤ _ := Finset.expect_le_expect (fun h _ =>
        ih (fun x => f x*f (x+h)) (fun x => mul_nonneg (hf x) (hf (x+h))))

/-- An iterated forward difference, with steps measured in physical time. -/
def cubeDiff {R : Type*} [AddGroup R] : List ℕ → (ℕ → R) → ℕ → R
  | [], f, a => f a
  | h :: hs, f, a => cubeDiff hs f (a + h) - cubeDiff hs f a

theorem cubeDiff_exp {R : Type*} [CommRing R] (x : R) (hs : List ℕ) (a : ℕ) :
    cubeDiff hs (fun n => x^n) a = x^a * (hs.map (fun h => x^h-1)).prod := by
  induction hs generalizing a with
  | nil => simp [cubeDiff]
  | cons h hs ih =>
    simp only [cubeDiff, ih, pow_add, List.map_cons, List.prod_cons]
    ring

theorem cubeDiff_sub {R : Type*} [AddCommGroup R] (hs : List ℕ) (f g : ℕ → R) (a : ℕ) :
    cubeDiff hs (fun n => f n - g n) a = cubeDiff hs f a - cubeDiff hs g a := by
  induction hs generalizing a with
  | nil => rfl
  | cons h hs ih => simp only [cubeDiff, ih]; abel

theorem cubeDiff_const {R : Type*} [AddCommGroup R] (c : R) (hs : List ℕ) (a : ℕ) :
    cubeDiff hs (fun _ => c) a = if hs = [] then c else 0 := by
  induction hs generalizing a with
  | nil => simp [cubeDiff]
  | cons h hs ih => simp [cubeDiff, ih]

/-- The shared right endpoint cancels from every nonempty cube, giving the
exact product of repunits that appears in the new denominator. -/
theorem common_endpoint_difference {R : Type*} [CommRing R] (x H : R)
    (hs : List ℕ) (hn : hs ≠ []) (a : ℕ) :
    -cubeDiff hs (fun n => H-x^n) a = x^a * (hs.map (fun h => x^h-1)).prod := by
  rw [cubeDiff_sub, cubeDiff_const, if_neg hn, cubeDiff_exp]
  simp

/-- The error hypothesis is local to the vertices of this particular cube. -/
def onCube : List ℕ → ℕ → (ℕ → Prop) → Prop
  | [], a, p => p a
  | h :: hs, a, p => onCube hs (a+h) p ∧ onCube hs a p

theorem cubeDiff_abs_le (hs : List ℕ) (a : ℕ) (f : ℕ → ℝ) (radius : ℝ)
    (small : onCube hs a (fun n => |f n| ≤ radius)) :
    |cubeDiff hs f a| ≤ 2^hs.length * radius := by
  induction hs generalizing a with
  | nil => simpa [cubeDiff] using small
  | cons h hs ih =>
    obtain ⟨h₁,h₂⟩ := small
    have bound := add_le_add (ih (a+h) h₁) (ih a h₂)
    calc
      |cubeDiff (h :: hs) f a| ≤ |cubeDiff hs f (a+h)| + |cubeDiff hs f a| :=
        abs_sub _ _
      _ ≤ _ := by simpa [pow_succ, mul_assoc, two_mul, mul_add] using bound

theorem cubeDiff_bin (hs : List ℕ) (hn : hs ≠ []) (a : ℕ) (f : ℕ → ℝ)
    (c radius : ℝ) (small : onCube hs a (fun n => |f n-c| ≤ radius)) :
    |cubeDiff hs f a| ≤ 2^hs.length * radius := by
  have bound := cubeDiff_abs_le hs a (fun n => f n-c) radius small
  rwa [cubeDiff_sub, cubeDiff_const, if_neg hn, sub_zero] at bound

theorem even_cubeDiff_of_odd (hs : List ℕ) (hn : hs ≠ []) (a : ℕ) (p : ℕ → ℤ)
    (odd : onCube hs a (fun n => Odd (p n))) : Even (cubeDiff hs p a) := by
  induction hs generalizing a with
  | nil => contradiction
  | cons h hs ih =>
    obtain ⟨o₁,o₂⟩ := odd
    by_cases he : hs = []
    · subst hs
      exact Odd.sub_odd o₁ o₂
    · exact Even.sub (ih he (a+h) o₁) (ih he a o₂)

/-- Two reduced approximants in the same signed squareclass. -/
theorem squareclass_difference {a b y A B Y s : ℤ}
    (h : a^2-2*b^2 = s*y^2) (h' : A^2-2*B^2 = s*Y^2) :
    (a*Y-A*y)*(a*Y+A*y) = 2*((b*Y)^2-(B*y)^2) := by
  linear_combination Y^2*h-y^2*h'

/-- Simultaneous deep hits yield one rational point before any denominator
reduction. Only the two positive integer multipliers and their sizes enter. -/
theorem deep_hits_determinant {a c B D : ℤ} (x e : ℝ)
    (bpos : 0 ≤ B) (dpos : 0 ≤ D)
    (ha : |(a:ℝ)-x*B| ≤ e) (hc : |(c:ℝ)-x*D| ≤ e)
    (small : ((B:ℝ)+D)*e < 1) : a*D = c*B := by
  have hB : (0:ℝ) ≤ B := by exact_mod_cast bpos
  have hD : (0:ℝ) ≤ D := by exact_mod_cast dpos
  have bound : |(a:ℝ)*D-(c:ℝ)*B| < 1 := calc
    _ = |((a:ℝ)-x*B)*D-((c:ℝ)-x*D)*B| := by
      apply congrArg abs
      ring
    _ ≤ |((a:ℝ)-x*B)*D| + |((c:ℝ)-x*D)*B| := abs_sub _ _
    _ = |(a:ℝ)-x*B| * D + |(c:ℝ)-x*D| * B := by
      rw [abs_mul, abs_mul, abs_of_nonneg hD, abs_of_nonneg hB]
    _ ≤ e*D+e*B := add_le_add (mul_le_mul_of_nonneg_right ha hD)
      (mul_le_mul_of_nonneg_right hc hB)
    _ < 1 := by linarith only [small]
  have boundInt : |a*D-c*B| < (1:ℤ) := by exact_mod_cast bound
  have := abs_lt.mp boundInt
  omega

/-- Removing two different, coprime strides from a shared period. This applies
to the gcd of the two repunits in different cells of the actual table. -/
theorem cross_stride_repunits (q q' u v : ℕ)
    (apart : q.Coprime (q'*v)) (other : q'.Coprime u) :
    Nat.gcd (10^(q*u)-1) (10^(q'*v)-1) = 10^(Nat.gcd u v)-1 := by
  rw [Nat.pow_sub_one_gcd_pow_sub_one, Nat.Coprime.gcd_mul_left_cancel u apart,
    Nat.Coprime.gcd_mul_left_cancel_right v other]

/-- At a later observation time the old rational numerator has been multiplied
by a power of ten. The small combined error glues the full rational lifts. -/
theorem glue_lifts {a c : ℤ} {b d : ℕ} (h : ℕ) (x e f : ℝ)
    (hb : 0 < b) (hd : 0 < d)
    (h₁ : |(10:ℝ)^h*a/b-x| ≤ e) (h₂ : |(c:ℝ)/d-x| ≤ f)
    (separation : ((b:ℝ)*d)*(e+f) < 1) :
    (10:ℤ)^h*a*d = c*b := by
  have bpos : (0:ℝ) < b := by exact_mod_cast hb
  have dpos : (0:ℝ) < d := by exact_mod_cast hd
  have gap : |(10:ℝ)^h*a/b-(c:ℝ)/d| ≤ e+f := calc
    _ ≤ |(10:ℝ)^h*a/b-x| + |x-(c:ℝ)/d| := abs_sub_le _ _ _
    _ ≤ _ := add_le_add h₁ ((abs_sub_comm _ _).trans_le h₂)
  have id : (10:ℝ)^h*a*d-c*b =
      ((b:ℝ)*d)*((10:ℝ)^h*a/b-(c:ℝ)/d) := by
    field_simp
    ring
  have hreal : |(10:ℝ)^h*a*d-c*b| < 1 := calc
    _ = ((b:ℝ)*d)*|(10:ℝ)^h*a/b-(c:ℝ)/d| := by
      rw [id, abs_mul, abs_of_pos (mul_pos bpos dpos)]
    _ ≤ ((b:ℝ)*d)*(e+f) := mul_le_mul_of_nonneg_left gap (mul_pos bpos dpos).le
    _ < _ := separation
  have hint : |(10:ℤ)^h*a*d-c*b| < (1:ℤ) := by exact_mod_cast hreal
  have := abs_lt.mp hint
  omega

/-- A nonzero grid point of denominator at most M cannot be closer to
zero than 1/M. The error margin recovers the full integer scale N. -/
theorem scale_le_difference_denominator {a : ℤ} {M N : ℕ} {e : ℝ}
    (hn : a ≠ 0) (nonneg : 0 ≤ e) (small : (N:ℝ)*e < 1)
    (upper : |(a:ℝ)| * N < (M:ℝ)*(1+e)) : N ≤ M := by
  by_contra! less
  have mplus : (M:ℝ)+1 ≤ N := by exact_mod_cast less
  have mN : (M:ℝ) ≤ N := by linarith only [mplus]
  have ae : 1 ≤ |(a:ℝ)| := by
    have ap : (0:ℤ) < |a| := abs_pos.mpr hn
    have az : (1:ℤ) ≤ |a| := by omega
    exact_mod_cast az
  have lower := mul_le_mul_of_nonneg_right ae (a := (N:ℝ)) (by positivity)
  have me := mul_le_mul_of_nonneg_right mN nonneg
  nlinarith only [upper, lower, mplus, me, small]

/-- A shared divisor of the period and the lag costs at least that many
extra decimal positions beyond k. All scale and period parameters are exact. -/
theorem period_exceeds_scale_with_gcd (k s g : ℕ) (hg : 1 ≤ g)
    (ge : (10:ℝ)^k*(10^g-1) ≤ 10^s-1) : k+g ≤ s := by
  by_contra! small
  have step : s+1 ≤ k+g := by omega
  have hp : (10:ℝ)^s*10 ≤ 10^k*10^g := by
    simpa only [pow_succ, pow_add] using
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) step)
  have gg : (10:ℝ) ≤ 10^g := by
    simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hg)
  have kp : 0 ≤ (10:ℝ)^k := by positivity
  nlinarith only [ge, hp, mul_nonneg (sub_nonneg.mpr gg) kp, kp]

/-- The geometric cofactors in the balanced-generator congruences are
coprime across different strides, uniformly in their two short labels. -/
theorem cross_stride_geometric_coprime (q q' u v : ℕ)
    (stride : q.Coprime q') (apart : q.Coprime (q'*v)) (other : q'.Coprime u) :
    Nat.Coprime (∑ t ∈ Finset.range q, ((10:ℕ)^u)^t)
      (∑ t ∈ Finset.range q', ((10:ℕ)^v)^t) := by
  by_contra fail
  obtain ⟨p,hp,ha,hb⟩ := Nat.Prime.not_coprime_iff_dvd.mp fail
  let X : ZMod p := 10
  have zero_sum (q₀ u₀ : ℕ)
      (hz : p ∣ ∑ t ∈ Finset.range q₀, ((10:ℕ)^u₀)^t) :
      ∑ t ∈ Finset.range q₀, (X^u₀)^t = 0 := by
    simpa [X] using (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mpr hz
  have full (q₀ u₀ : ℕ)
      (z : ∑ t ∈ Finset.range q₀, (X^u₀)^t = 0) : orderOf X ∣ q₀*u₀ := by
    apply orderOf_dvd_of_pow_eq_one
    rw [Nat.mul_comm, pow_mul]
    have hz := geom_sum_mul (X^u₀) q₀
    rw [z, zero_mul] at hz
    exact sub_eq_zero.mp hz.symm
  have za := zero_sum q u ha
  have zb := zero_sum q' v hb
  have common := Nat.dvd_gcd (full q u za) (full q' v zb)
  rw [Nat.Coprime.gcd_mul_left_cancel u apart,
    Nat.Coprime.gcd_mul_left_cancel_right v other] at common
  have xu := orderOf_dvd_iff_pow_eq_one.mp (common.trans (Nat.gcd_dvd_left u v))
  have xv := orderOf_dvd_iff_pow_eq_one.mp (common.trans (Nat.gcd_dvd_right u v))
  simp [xu] at za
  simp [xv] at zb
  have pa : p ∣ q := (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mp za
  have pb : p ∣ q' := (ZMod.natCast_zmod_eq_zero_iff_dvd _ p).mp zb
  have both := Nat.dvd_gcd pa pb
  rw [stride.gcd_eq_one] at both
  exact hp.not_dvd_one both

/-- The greatest positive scalar modulus of a difference of balanced
generators is unchanged by the common norm-one Pell unit. Coordinates are
written in the integral basis (1, sqrt 2). -/
theorem maximal_balanced_modulus (a b U W r s v M : ℤ)
    (primitive : U*a+W*b=1) (unitNorm : r^2-2*s^2=1) :
    (M ∣ v*(a*r+2*b*s) ∧ M ∣ v*(a*s+b*r)) ↔ M ∣ v := by
  constructor
  · rintro ⟨h₁,h₂⟩
    have total := dvd_add (dvd_mul_of_dvd_right h₁ (U*r-W*s))
      (dvd_mul_of_dvd_right h₂ (W*r-2*U*s))
    have eq : (U*r-W*s)*(v*(a*r+2*b*s))+(W*r-2*U*s)*(v*(a*s+b*r)) = v := calc
      _ = v*(U*a+W*b)*(r^2-2*s^2) := by ring
      _ = _ := by rw [primitive, unitNorm]; ring
    exact eq ▸ total
  · intro h
    exact ⟨dvd_mul_of_dvd_left h _, dvd_mul_of_dvd_left h _⟩

/-- Exact signed norm difference with a common rational correction. -/
theorem norm_difference_on_template {R : Type*} [CommRing R] (z c x y : R) :
    ((z*x+c)^2-2*x^2)-((z*y+c)^2-2*y^2) =
      (x-y)*((z^2-2)*(x+y)+2*z*c) := by ring

end DecimalBlocks.PrimeWindowEndpointLabels
