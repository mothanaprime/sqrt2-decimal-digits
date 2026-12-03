import DecimalBlocks.FixedHSimultaneousLift

namespace DecimalBlocks.FixedHPhasePatterns

/-- Multiplication by a unit followed by centering at a power of ten. The
last term is the entire error made by using the limiting phase interval. -/
theorem center_correction {x W A B phase e a b X : ℝ}
    (emb : W=A+B*x) (norm : (A-B*x)*W=1) (seed : e=a-b*x) :
    (2*x*W)*(B*a+A*b-phase*W*X) =
      (W^2)*(2*x*(b-phase*X)+e)-e := by
  have gap : W^2-2*x*B*W=1 := by
    linear_combination norm + W*emb
  rw [seed]
  linear_combination -(a-b*x)*gap - (2*x*W*b)*emb

/-- A single interval in phase space puts the corrected coefficient into
a designated prefix bin. -/
theorem phase_window {c X t u phase : ℝ} (hp : 0 < phase)
    (lo : 0 < X+t) (hi : 0 < X+u)
    (left : c/(X+u) ≤ phase) (right : phase ≤ c/(X+t)) :
    t ≤ c/phase-X ∧ c/phase-X ≤ u := by
  have h1 := (div_le_iff₀ hi).mp left
  have h2 := (le_div_iff₀ lo).mp right
  constructor
  · apply le_sub_iff_add_le.mpr
    apply (le_div_iff₀ hp).mpr
    nlinarith
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ hp).mpr
    nlinarith

/-- Inverse of a number congruent to 1 modulo 10, to variable precision. -/
def inverseLift (t : ℤ) : ℕ → ℤ
  | 0 => 0
  | v+1 => 1-10*t*inverseLift t v

theorem inverseLift_identity (v : ℕ) (t : ℤ) :
    (1+10*t)*inverseLift t v-1 = -((-10*t)^v) := by
  induction v with
  | zero => simp [inverseLift]
  | succ v ih =>
    simp only [inverseLift, pow_succ]
    linear_combination (-10*t)*ih

/-- A common Pell multiplier permutes all terminal patterns modulo 10^v. -/
theorem suffix_surjective (v : ℕ) (A t target : ℤ) (hA : A=1+10*t) :
    ∃ s : ℤ, (10:ℤ)^v ∣ A*s-target := by
  refine ⟨inverseLift t v*target, -((-t)^v)*target, ?_⟩
  rw [hA]
  have h := inverseLift_identity v t
  have hn : ((-10:ℤ)*t)^v=(10:ℤ)^v*(-t)^v := by rw [← mul_pow]; ring_nf
  rw [hn] at h
  linear_combination target*h

theorem suffix_transport (v I : ℕ) (A B a b target : ℤ) (hI : v ≤ I)
    (ha : (10:ℤ)^v ∣ a) (hs : (10:ℤ)^v ∣ A*b-target) :
    (10:ℤ)^v ∣ (B*a+A*b-(10:ℤ)^I)-target := by
  obtain ⟨k, hk⟩ := ha
  obtain ⟨r, hr⟩ := hs
  obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hI
  refine ⟨B*k+r-10^s, ?_⟩
  rw [pow_add, hk]
  linear_combination hr

/-- Lifting the identity modulo 10 under tenth powers, in particular for
the Pell unit in the quadratic integer ring. -/
theorem decimal_period {R : Type*} [CommRing R] (z : R) (v : ℕ) :
    (10:R)^(v+1) ∣ (1+10*z)^(10^v : ℕ)-1 := by
  induction v with
  | zero => simp
  | succ v ih =>
    let D := (10:R)^(v+1)
    obtain ⟨a,ha⟩ := ih
    change (1+10*z)^(10^v : ℕ)-1 = D*a at ha
    have hv : (1+10*z)^(10^v : ℕ)=1+D*a := by linear_combination ha
    rw [pow_succ (10:ℕ) v, pow_mul, hv, pow_succ (10:R) (v+1)]
    change D*10 ∣ (1+D*a)^10-1
    let x := D*a
    have expand : (1+x)^10-1=10*x+x^2*(45+120*x+210*x^2+252*x^3+210*x^4+
        120*x^5+45*x^6+10*x^7+x^8) := by ring
    rw [show D*a=x from rfl, expand]
    let B := 45+120*x+210*x^2+252*x^3+210*x^4+120*x^5+45*x^6+10*x^7+x^8
    change D*10 ∣ 10*x+x^2*B
    refine ⟨a+10^v*a^2*B, ?_⟩
    dsimp only [x, D]
    rw [pow_succ]
    ring

theorem pell_decimal_period (v : ℕ) :
    (10:Zsqrtd 2)^(v+1) ∣ FixedHSimultaneousLift.unit^(10^v : ℕ)-1 := by
  have key : FixedHSimultaneousLift.unit=1+10*(⟨1960,1386⟩ : Zsqrtd 2) := by decide
  rw [key]
  exact decimal_period _ _

/-- With fixed offsets a scale has at most one label per row, so it can
realize at most one prescribed list. -/
theorem pattern_capacity (H m labels : ℕ)
    (row : Fin H → Fin m → Fin labels → Prop)
    (unique : ∀ h i x y, row h i x → row h i y → x=y)
    (covers : ∀ w : Fin m → Fin labels, ∃ h, ∀ i, row h i (w i)) :
    labels^m ≤ H := by
  classical
  choose enc cert using covers
  have inj : Function.Injective enc := by
    intro u v eq
    funext i
    exact unique (enc v) i (u i) (v i) (eq ▸ cert u i) (cert v i)
  simpa using Fintype.card_le_of_injective enc inj

end DecimalBlocks.FixedHPhasePatterns
