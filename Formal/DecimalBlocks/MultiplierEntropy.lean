import DecimalBlocks.AffineEntropy
import Mathlib.Tactic

namespace DecimalBlocks.MultiplierEntropy

open Finset SingleOrbitLanguage
noncomputable section

/-- Integer labels of the k-digit words seen in any of the indicated multiples. -/
def seen (x : ℝ) (k : ℕ) (M : Finset ℕ) : Finset ℤ := by
  classical
  exact M.biUnion (fun m =>
    (tailWords (realDigitStream (m*x)) 0 k).image (fun w => (wordValue w : ℤ)))

private theorem grid_mod (v : ℝ) (k : ℕ) :
    ⌊(10:ℝ)^k * Int.fract v⌋ = ⌊(10:ℝ)^k*v⌋ % (10:ℤ)^k := by
  let K : ℤ := 10^k
  have kp : (0:ℝ)<(K:ℝ) := by dsimp [K]; positivity
  have eq : (K:ℝ)*v = (K:ℝ)*Int.fract v + ((K*⌊v⌋:ℤ):ℝ) := by
    rw [Int.fract,Int.cast_mul]; ring
  have lo : 0 ≤ ⌊(K:ℝ)*Int.fract v⌋ := Int.floor_nonneg.mpr
    (mul_nonneg kp.le (Int.fract_nonneg _))
  have hi : ⌊(K:ℝ)*Int.fract v⌋ < K := Int.floor_lt.mpr (by
    simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one v) kp)
  change ⌊(10:ℝ)^k * Int.fract v⌋ = _
  have id : ⌊(K:ℝ)*v⌋ % K = ⌊(K:ℝ)*Int.fract v⌋ := by
    rw [eq,Int.floor_add_intCast,Int.add_mul_emod_self_left,Int.emod_eq_of_lt lo hi]
  simpa [K] using id.symm

private def leftLabel (m : ℕ) (a : ℤ) (s : ℕ) : ℤ := ⌊(m:ℝ)*a / 10^s⌋

/-- At most two output labels per fine input word, including wraparound at 1. -/
theorem two_labels (x : ℝ) (m n k s : ℕ) (cap : m≤10^s) :
    ∃ e ∈ ({0,1}:Finset ℤ), radixBlock 10 n k (m*x) =
      (leftLabel m (radixBlock 10 n (k+s) x) s + e) % (10:ℤ)^k := by
  let t := Int.fract ((10:ℝ)^n*x)
  let a := radixBlock 10 n (k+s) x
  let D : ℝ := 10^s
  let v := (10:ℝ)^k * ((m:ℝ)*t)
  have dp : 0 < D := by dsimp [D]; positivity
  have upper : (m:ℝ) ≤ D := by dsimp [D]; exact_mod_cast cap
  have aa : a = ⌊D*((10:ℝ)^k*t)⌋ := by
    dsimp only [a]; rw [radixBlock_eq_floor_fract]
    change ⌊(10:ℝ)^(k+s)*t⌋ = ⌊(10:ℝ)^s*((10:ℝ)^k*t)⌋
    rw [pow_add,mul_comm ((10:ℝ)^k) ((10:ℝ)^s),mul_assoc]
  have bounds := Int.floor_eq_iff.mp aa.symm
  have le : (m:ℝ)*a / D ≤ v := by
    rw [div_le_iff₀ dp]
    calc _ ≤ m*(D*(10^k*t)) := mul_le_mul_of_nonneg_left bounds.1 (Nat.cast_nonneg _)
         _ = _ := by dsimp [v]; ring
  have lt : v < (m:ℝ)*a / D + 1 := by
    by_cases zm : m = 0
    · simp [v,zm]
    have h := mul_lt_mul_of_pos_left bounds.2 (by exact_mod_cast Nat.pos_of_ne_zero zm : (0:ℝ)<m)
    rw [show (m:ℝ)*a / D + 1 = (m*a+D)/D by field_simp,lt_div_iff₀ dp]
    dsimp [v]; nlinarith only [h,upper]
  let e := ⌊v⌋ - leftLabel m a s
  have a0 : leftLabel m a s ≤ ⌊v⌋ := Int.floor_le_floor le
  have a1 : ⌊v⌋ ≤ leftLabel m a s + 1 := by
    have z := Int.floor_le_floor lt.le
    rwa [Int.floor_add_one] at z
  refine ⟨e, ?_, ?_⟩
  · simp only [mem_insert,mem_singleton]; dsimp [e]; omega
  · have es : leftLabel m a s + e = ⌊v⌋ := by dsimp [e]; omega
    change _ = (leftLabel m a s + e) % _
    rw [es,radixBlock_eq_floor_fract]
    have eq : (10:ℝ)^n*(m*x) = (m:ℝ)*t+((m*⌊(10:ℝ)^n*x⌋:ℤ):ℝ) := by
      dsimp only [t]; rw [Int.fract,Int.cast_mul,Int.cast_natCast]; ring
    change ⌊(10:ℝ)^k * Int.fract ((10:ℝ)^n * (m*x))⌋ = _
    rw [eq,Int.fract_add_intCast,grid_mod]

/-- Covering k-cylinders by M multiplied orbits only uses words s digits finer. -/
theorem coverage_bound (x : ℝ) (hx : 0≤x) (k s : ℕ) (M : Finset ℕ)
    (cap : ∀ m∈M, m≤10^s) :
    (seen x k M).card ≤ 2*M.card*(tailWords (realDigitStream x) 0 (k+s)).card := by
  classical
  let P := tailWords (realDigitStream x) 0 (k+s)
  let choices := (M ×ˢ P) ×ˢ ({0,1}:Finset ℤ)
  let label (u : (ℕ × (Fin (k+s) → Fin 10)) × ℤ) :=
    (leftLabel u.1.1 (wordValue u.1.2) s + u.2) % (10:ℤ)^k
  have sub : seen x k M ⊆ choices.image label := by
    intro i hi
    obtain ⟨m,hm,hi'⟩ := mem_biUnion.mp hi
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hi'
    obtain ⟨n,_,rfl⟩ := (mem_filter.mp hw).2
    obtain ⟨e,he,encoded⟩ := two_labels x m n k s (cap m hm)
    let w' := wordAt (realDigitStream x) (k+s) n
    have hw' : w' ∈ P := mem_filter.mpr ⟨mem_univ _,n,Nat.zero_le n,rfl⟩
    refine mem_image.mpr ⟨((m,w'),e), mem_product.mpr ⟨mem_product.mpr ⟨hm,hw'⟩,he⟩, ?_⟩
    dsimp only [label,w']
    rw [wordValue_digits x hx,wordValue_digits _ (mul_nonneg (Nat.cast_nonneg _) hx),encoded]
  calc
    _ ≤ (choices.image label).card := card_le_card sub
    _ ≤ choices.card := card_image_le
    _ = _ := by simp [choices,P,card_product]; ring

open Filter AffineEntropy
open scoped Topology

/-- Exponential coverage across a subexponential family of integer multiples
forces entropy in the original expansion. L is the limiting ratio of fine
input word length to output word length along any increasing scale sequence. -/
theorem entropy_from_coverage (x b L : ℝ) (k s : ℕ → ℕ) (M : ℕ → Finset ℕ)
    (go : Tendsto k atTop atTop)
    (cap : ∀ i, ∀ m ∈ M i, m ≤ 10^(s i))
    (cost : Tendsto (fun i => Real.log (2*(M i).card : ℝ) / k i) atTop (𝓝 0))
    (stretch : Tendsto (fun i => ((k i + s i : ℕ):ℝ) / k i) atTop (𝓝 L))
    (cover : ∀ᶠ i in atTop, Real.exp (b * k i) ≤ (seen (Int.fract x) (k i) (M i)).card) :
    b ≤ entropy x * L := by
  have large : Tendsto (fun i => k i+s i) atTop atTop :=
    tendsto_atTop_mono (fun i => Nat.le_add_right _ _) go
  have ent := (entropy_limit x).comp large
  have lim := cost.add (ent.mul stretch)
  rw [zero_add] at lim
  apply le_of_tendsto_of_tendsto tendsto_const_nhds lim
  filter_upwards [cover,go.eventually (eventually_gt_atTop (0:ℕ))] with i hc hk
  let U := (seen (Int.fract x) (k i) (M i)).card
  let F := count x 0 (k i+s i)
  have obs : (U:ℝ) ≤ 2 * ((M i).card:ℝ) * (F:ℝ) := by
    exact_mod_cast coverage_bound (Int.fract x) (Int.fract_nonneg _) (k i) (s i) (M i) (cap i)
  have g := hc.trans obs
  have positive := (Real.exp_pos _).trans_le g
  have fm : (2 * ((M i).card : ℝ)) ≠ 0 := by
    intro z; rw [z,zero_mul] at positive; exact lt_irrefl _ positive
  have fp : (F:ℝ) ≠ 0 := by
    intro z; rw [z,mul_zero] at positive; exact lt_irrefl _ positive
  have lower := Real.log_le_log (Real.exp_pos _) g
  rw [Real.log_exp,Real.log_mul fm fp] at lower
  have kr : (0:ℝ) < k i := by exact_mod_cast hk
  have kp : (0:ℝ) < ((k i+s i:ℕ):ℝ) := by exact_mod_cast (hk.trans_le (Nat.le_add_right (k i) (s i)))
  change b ≤ Real.log (2 * ((M i).card:ℝ)) / k i +
    Real.log (F:ℝ) / ((k i+s i:ℕ):ℝ) * (((k i+s i:ℕ):ℝ) / k i)
  rw [div_mul_div_cancel₀ kp.ne',←add_div,le_div_iff₀ kr]
  exact lower

end
end DecimalBlocks.MultiplierEntropy
