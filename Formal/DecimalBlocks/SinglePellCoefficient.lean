import DecimalBlocks.WordTripleFibres
import DecimalBlocks.WordTripleSharedNorm

namespace DecimalBlocks.SinglePellCoefficient

open Finset WordTripleFibres WordLibrarySums WordSumPaths WordSumCore

/-- With the terminal decimal zeros removed, a positive integer has a
unique coefficient and shift, even when its coefficient is divisible by 2 or 5. -/
theorem unique_shift {a b t u : ℕ} (ha : ¬ 10 ∣ a) (hb : ¬ 10 ∣ b)
    (eq : 10^t*a = 10^u*b) : a=b ∧ t=u := by
  have bound {a b t u : ℕ} (nd : ¬ 10 ∣ a) (e : 10^t*a=10^u*b) : u ≤ t := by
    by_contra! lt
    obtain ⟨v,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ u by omega)
    have r : 10^t*a=10^t*(10*(10^v*b)) := by rw [e, pow_add, pow_succ]; ring
    exact nd ⟨_,Nat.mul_left_cancel (by positivity) r⟩
  have tu := (bound hb eq.symm).antisymm (bound ha eq)
  subst u
  exact ⟨Nat.mul_left_cancel (by positivity) eq,rfl⟩

private theorem shifted_hit {x : ℝ} {n h l I t : ℕ} (ht : t ≤ h)
    (hit : Near x ((10:ℤ)^I + l) (27/10^(n+h))) :
    ∃ p : ℤ, |(10:ℝ)^n*(((10:ℝ)^(I+t)+10^t*l)*x-p)| ≤ 27 := by
  obtain ⟨p,hp⟩ := hit
  push_cast at hp
  refine ⟨(10:ℤ)^t*p,?_⟩
  push_cast
  have id : (10:ℝ)^n*((10^(I+t)+10^t*l)*x-10^t*p) =
      (10^n*10^t)*((10^I+l)*x-p) := by rw [pow_add]; ring
  rw [id,abs_mul,abs_of_nonneg (by positivity : 0≤ (10:ℝ)^n*10^t)]
  have le : (10:ℝ)^t ≤ 10^h := pow_le_pow_right₀ (by norm_num) ht
  calc
    _ ≤ ((10:ℝ)^n * 10^h) * (27/10^(n+h)) := by gcongr
    _ = _ := by rw [← pow_add]; field_simp

/-- Equality of two actual crops cancels the unrestricted late indices.
The remaining nearest-integer approximation involves only shifted coefficients. -/
theorem equal_crop_near {x : ℝ} {n h a b I J t u : ℕ} (ht : t≤h) (hu : u≤h)
    (hit : Near x ((10:ℤ)^I + a) (27/10^(n+h)))
    (hit' : Near x ((10:ℤ)^J + b) (27/10^(n+h)))
    (eq : cell x n (I+t) ≡ cell x n (J+u) [ZMOD (10:ℤ)^n]) :
    Near x ((10:ℤ)^t*a - 10^u*b) (56/10^n) := by
  obtain ⟨p,hp⟩ := shifted_hit ht hit
  obtain ⟨r,hr⟩ := shifted_hit hu hit'
  obtain ⟨s,hs⟩ := WordTripleSharedNorm.pair_return (eq.add_right (cell x n 0))
  simp only [WordSumTriples.frequency, pow_zero, add_sub_add_right_eq_sub,
    Int.cast_sub,Int.cast_pow, Int.cast_ofNat] at hs
  refine ⟨p-r-s, ?_⟩
  push_cast
  rw [le_div_iff₀ (by positivity : 0 < (10:ℝ)^n)]
  have id : 10^n*((10^t*a-10^u*b)*x-(p-r-s)) =
      10^n*((10^(I+t)+10^t*a)*x-p) - 10^n*((10^(J+u)+10^u*b)*x-r) -
      10^n*((10^(I+t)-10^(J+u))*x-s) := by ring
  rw [mul_comm, ← abs_of_nonneg (by positivity : 0 ≤ (10:ℝ)^n), ← abs_mul,id, abs_le]
  rw [abs_le] at hp hr
  rw [abs_lt] at hs
  constructor <;> linarith

/-- At each compatible precision, one late hit per bounded coefficient
suffices. Every coefficient is counted modulo its terminal power of ten. -/
theorem complexity_of_coefficient_hits (n h Q : ℕ) (L : Finset ℕ) (partner : ℕ → ℕ)
    (fit : 224*Q*10^h < 10^n)
    (size : ∀ a ∈ L, a ≤ Q) (reduced : ∀ a ∈ L, ¬ 10 ∣ a)
    (hit : ∀ a ∈ L, Near (Real.sqrt 2) ((10:ℤ)^(partner a)+a) (27/10^(n+h))) :
    L.card*(h+1) ≤ (fullLibrary (Real.sqrt 2) n).card := by
  classical
  let label (p : ℕ×ℕ) : ZMod (10^n) := cell (Real.sqrt 2) n (partner p.1+p.2)
  have incl (p) (_ : p ∈ L.product (range (h+1))) : label p ∈ fullLibrary (Real.sqrt 2) n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_,rfl⟩⟩
  have count := Finset.card_le_card_of_injOn label incl (by
    rintro ⟨a,t⟩ hat ⟨b,u⟩ hbu eq
    obtain ⟨ha,ht⟩ := Finset.mem_product.mp hat
    obtain ⟨hb,hu⟩ := Finset.mem_product.mp hbu
    have tbound : t ≤ h := by have := Finset.mem_range.mp ht; omega
    have ubound : u ≤ h := by have := Finset.mem_range.mp hu; omega
    let q : ℤ := (10:ℤ)^t*a-10^u*b
    obtain ⟨z,hz⟩ := equal_crop_near tbound ubound (hit a ha) (hit b hb)
      (by simpa using (ZMod.intCast_eq_intCast_iff _ _ (10^n)).mp eq)
    change |(q:ℝ)*Real.sqrt 2-z| ≤ _ at hz
    have shifted_le (a t : ℕ) (ha : a ∈ L) (ht : t ≤ h) : 10^t*a ≤ 10^h*Q :=
      Nat.mul_le_mul (Nat.pow_le_pow_right (by decide) ht) (size a ha)
    have lim : |q| ≤ (10:ℤ)^h * Q := by
      rw [abs_le]
      have A : (10:ℤ)^t*a ≤ 10^h*Q := by exact_mod_cast shifted_le a t ha tbound
      have B : (10:ℤ)^u*b ≤ 10^h*Q := by exact_mod_cast shifted_le b u hb ubound
      dsimp [q]
      have az : 0 ≤ (10:ℤ)^t*a := by positivity
      have bz : 0 ≤ (10:ℤ)^u*b := by positivity
      omega
    have zero : q = 0 := by
      by_contra hq
      have lb := PrimeStrideMoments.sqrt_two_gap (-z) q hq
      rw [Int.cast_neg, neg_add_eq_sub, mul_comm (Real.sqrt 2) _] at lb
      have limR : |(q:ℝ)| ≤ (10:ℝ)^h * Q := by exact_mod_cast lim
      have bad : 1 ≤ (4*((10:ℝ)^h*Q)) * (56/10^n) := lb.trans
        (mul_le_mul (mul_le_mul_of_nonneg_left limR (by norm_num)) hz (abs_nonneg _) (by positivity))
      rw [← mul_div_assoc, le_div_iff₀ (by positivity)] at bad
      have ok : 224*(Q:ℝ)*10^h < 10^n := by exact_mod_cast fit
      nlinarith
    have natEq : 10^t*a = 10^u*b := by exact_mod_cast sub_eq_zero.mp zero
    have r := unique_shift (reduced a ha) (reduced b hb) natEq
    exact Prod.ext r.1 r.2)
  simpa using count

end DecimalBlocks.SinglePellCoefficient
