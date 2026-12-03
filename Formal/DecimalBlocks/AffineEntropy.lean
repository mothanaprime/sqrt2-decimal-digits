import DecimalBlocks.WordValue
import DecimalBlocks.SingleOrbitLanguage
import Mathlib.Tactic

namespace DecimalBlocks.AffineEntropy

open Finset Filter SingleOrbitLanguage
open scoped Topology
noncomputable section

/-- Actual word complexity of the mechanical decimal expansion, allowing all
real inputs by reading their fractional parts. T is a common starting cutoff. -/
def count (x : ℝ) (T k : ℕ) : ℕ := (tailWords (realDigitStream (Int.fract x)) T k).card

private def cells (x : ℝ) (T k : ℕ) : Finset ℤ :=
  (tailWords (realDigitStream (Int.fract x)) T k).image (fun w => (wordValue w : ℤ))

private theorem card_cells (x : ℝ) (T k : ℕ) : (cells x T k).card = count x T k := by
  apply card_image_of_injective
  intro u v eq
  change (wordValue u : ℤ) = (wordValue v : ℤ) at eq
  exact wordValue_injective k (by exact_mod_cast eq)

private theorem fract_pow (x : ℝ) (n : ℕ) :
    Int.fract ((10:ℝ)^n*Int.fract x) = Int.fract ((10:ℝ)^n*x) := by
  have split : (10:ℝ)^n*Int.fract x=(10:ℝ)^n*x+((-10^n*⌊x⌋:ℤ):ℝ) := by
    simp only [Int.fract,Int.cast_mul,Int.cast_neg,Int.cast_pow,Int.cast_ofNat]
    ring
  rw [split,Int.fract_add_intCast]

private theorem cell_mem {x : ℝ} {T k : ℕ} {w : ℤ} :
    w ∈ cells x T k ↔ ∃ i ≥ T, radixBlock 10 i k x = w := by
  classical
  have eq (i : ℕ) : (wordValue (wordAt (realDigitStream (Int.fract x)) k i):ℤ) =
      radixBlock 10 i k x := by
    rw [wordValue_digits _ (Int.fract_nonneg _),radixBlock_eq_floor_fract,radixBlock_eq_floor_fract]
    change ⌊(10:ℝ)^k*Int.fract ((10:ℝ)^i*Int.fract x)⌋=_
    rw [fract_pow]; norm_num
  constructor
  · intro h
    obtain ⟨u,hu,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,rfl⟩ := (mem_filter.mp hu).2
    exact ⟨i,hi,(eq i).symm⟩
  · rintro ⟨i,hi,rfl⟩
    exact mem_image.mpr ⟨_,mem_filter.mpr ⟨mem_univ _,i,hi,rfl⟩,eq i⟩

private theorem positive (x : ℝ) (T k : ℕ) : 0 < count x T k := by
  rw [←card_cells]
  exact card_pos.mpr ⟨_,cell_mem.mpr ⟨T,le_rfl,rfl⟩⟩

private def whole (x : ℝ) (n : ℕ) : ℤ := ⌊(10:ℝ)^n*x⌋

private theorem block_mod (x : ℝ) (i k : ℕ) :
    radixBlock 10 i k x % 10^k = radixBlock 10 i k x := by
  rw [radixBlock_eq_floor_fract]
  apply Int.emod_eq_of_lt (Int.floor_nonneg.mpr (mul_nonneg (by positivity) (Int.fract_nonneg _)))
  apply Int.floor_lt.mpr
  push_cast
  simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((10:ℝ)^i*x))
    (by positivity : 0<(10:ℝ)^k)

/-- A sum has at most two output cells for each pair of input cells, including
terminating expansions and equality at cell boundaries. -/
theorem sum_count (x y : ℝ) (T k : ℕ) :
    count (x+y) T k ≤ 2*count x T k*count y T k := by
  classical
  let c (n : ℕ) := whole (x+y) n-whole x n-whole y n
  have carry (n : ℕ) : c n ∈ ({0,1}:Finset ℤ) := by
    have lo := Int.floor_le ((10:ℝ)^n*(x+y))
    have hi := Int.lt_floor_add_one ((10:ℝ)^n*(x+y))
    have lx := Int.floor_le ((10:ℝ)^n*x)
    have ux := Int.lt_floor_add_one ((10:ℝ)^n*x)
    have ly := Int.floor_le ((10:ℝ)^n*y)
    have uy := Int.lt_floor_add_one ((10:ℝ)^n*y)
    have e : (-1:ℝ)<(c n:ℝ) ∧ (c n:ℝ)<2 := by
      dsimp [c,whole]; push_cast
      rw [mul_add] at lo hi ⊢
      constructor <;> linarith
    have l : -1 < c n := by exact_mod_cast e.1
    have u : c n < 2 := by exact_mod_cast e.2
    simp only [mem_insert,mem_singleton]
    omega
  let S := (cells x T k ×ˢ cells y T k) ×ˢ ({0,1}:Finset ℤ)
  let f (v : (ℤ×ℤ)×ℤ) := (v.1.1+v.1.2+v.2)%10^k
  have sub : cells (x+y) T k ⊆ S.image f := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := cell_mem.mp hw
    refine mem_image.mpr ⟨((radixBlock 10 i k x,radixBlock 10 i k y),c (i+k)),
      mem_product.mpr ⟨mem_product.mpr ⟨cell_mem.mpr ⟨i,hi,rfl⟩,
        cell_mem.mpr ⟨i,hi,rfl⟩⟩,carry _⟩,?_⟩
    have eq : radixBlock 10 i k x+radixBlock 10 i k y+c (i+k) =
        radixBlock 10 i k (x+y)+10^k*c i := by
      dsimp [c,whole,radixBlock]; ring
    dsimp [f]
    rw [eq,Int.add_mul_emod_self_left,block_mod]
  have h := (card_le_card sub).trans card_image_le
  simpa [S,card_cells,Nat.mul_comm,Nat.mul_assoc,Nat.mul_left_comm] using h

private theorem fixed_cell (t : ℝ) (a : ℤ) (fixed : 10*t=t+a) (T k : ℕ) :
    count t T k ≤ 1 := by
  have orbit (n : ℕ) : ∃ z : ℤ, (10:ℝ)^n*t=t+z := by
    induction n with
    | zero => exact ⟨0,by simp⟩
    | succ n ih =>
      obtain ⟨z,eq⟩ := ih
      refine ⟨a+10*z,?_⟩
      push_cast
      rw [pow_succ',mul_assoc,eq,mul_add,fixed]
      ring
  have sub : cells t T k ⊆ {⌊(10:ℝ)^k*Int.fract t⌋} := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := cell_mem.mp hw
    obtain ⟨z,eq⟩ := orbit i
    rw [mem_singleton,radixBlock_eq_floor_fract]
    change ⌊(10:ℝ)^k*Int.fract ((10:ℝ)^i*t)⌋=_
    rw [eq,Int.fract_add_intCast]
  simpa [card_cells] using card_le_card sub

/-- The repeating decimal 7/9 costs at most one bit of ambiguity per word
in both directions, regardless of the word length. -/
theorem seven_ninths_counts (x : ℝ) (T k : ℕ) :
    count (x-7/9) T k ≤ 2*count x T k ∧ count x T k ≤ 2*count (x-7/9) T k := by
  have forward := (sum_count x (-(7/9)) T k).trans
    (Nat.mul_le_mul_left _ (fixed_cell (-(7/9)) (-7) (by norm_num) T k))
  have back := (sum_count (x-7/9) (7/9) T k).trans
    (Nat.mul_le_mul_left _ (fixed_cell (7/9) 7 (by norm_num) T k))
  exact ⟨by simpa [sub_eq_add_neg] using forward, by simpa using back⟩

/-- Clear denominators of an affine map, writing b*y = a*x+z with integers.
The two endpoint carries each lie in a fixed interval of integers. -/
theorem relation_count (x y : ℝ) (a b z : ℤ) (hb : b ≠ 0)
    (rel : (b:ℝ)*y = a*x+z) (T k : ℕ) :
    count y T k ≤ (2*(a.natAbs+b.natAbs)+1)^2*count x T k := by
  classical
  let K := a.natAbs+b.natAbs
  let S : Finset ℤ := Icc (-(K:ℤ)) (K:ℤ)
  let c (n : ℕ) := b*whole y n-a*whole x n-z*(10:ℤ)^n
  have bounded (n : ℕ) : c n ∈ S := by
    let P : ℝ := 10^n
    have eq : (c n:ℝ) = (a:ℝ)*Int.fract (P*x)-(b:ℝ)*Int.fract (P*y) := by
      simp only [c,whole,P,Int.fract,Int.cast_sub,Int.cast_mul,Int.cast_pow,Int.cast_ofNat]
      linear_combination (10:ℝ)^n * rel
    have lim (t : ℝ) (m : ℤ) : |(m:ℝ)*Int.fract (P*t)| ≤ |(m:ℝ)| := by
      rw [abs_mul,abs_of_nonneg (Int.fract_nonneg _)]
      exact mul_le_of_le_one_right (abs_nonneg _) (Int.fract_lt_one _).le
    have bound := (abs_sub _ _).trans (add_le_add (lim x a) (lim y b))
    rw [←eq] at bound
    have kr : (K:ℝ)=|(a:ℝ)|+|(b:ℝ)| := by
      exact_mod_cast (show (K:ℤ)=|a|+|b| by simp [K])
    rw [←kr,abs_le] at bound
    apply mem_Icc.mpr
    exact ⟨by exact_mod_cast bound.1,by exact_mod_cast bound.2⟩
  let V := (cells x T k ×ˢ S) ×ˢ S
  let f (v : (ℤ×ℤ)×ℤ) := a*v.1.1 + v.1.2 - 10^k*v.2
  have subset : (cells y T k).image (fun w => b*w) ⊆ V.image f := by
    intro q h
    obtain ⟨w,hw,rfl⟩ := mem_image.mp h
    obtain ⟨i,hi,rfl⟩ := cell_mem.mp hw
    refine mem_image.mpr ⟨((radixBlock 10 i k x,c (i+k)),c i),
      mem_product.mpr ⟨mem_product.mpr ⟨cell_mem.mpr ⟨i,hi,rfl⟩,bounded _⟩,bounded _⟩,?_⟩
    dsimp [f,c,whole,radixBlock]
    rw [pow_add (10:ℤ)]; ring
  have inject : Function.Injective (fun w : ℤ => b*w) := fun u v h => mul_left_cancel₀ hb h
  have size : S.card = 2*K+1 := by
    dsimp [S]; rw [Int.card_Icc]; omega
  have h := (card_le_card subset).trans card_image_le
  rw [card_image_of_injective _ inject] at h
  simpa [V,size,card_cells,K,pow_two,Nat.mul_comm,Nat.mul_left_comm,Nat.mul_assoc] using h

/-- The exponential growth rate of this individual real's distinct decimal
words. Existence in the definition comes from submultiplicativity. -/
def entropy (x : ℝ) : ℝ := (entropy_exists (realDigitStream (Int.fract x)) 0).choose

theorem entropy_limit (x : ℝ) :
    Tendsto (fun k : ℕ => Real.log (count x 0 k)/k) atTop (𝓝 (entropy x)) :=
  (entropy_exists (realDigitStream (Int.fract x)) 0).choose_spec

private theorem entropy_le_of_count (x y : ℝ) (C : ℕ) (hc : 0<C)
    (cap : ∀ k, count y 0 k ≤ C*count x 0 k) : entropy y ≤ entropy x := by
  have lim := (tendsto_const_div_atTop_nhds_zero_nat (Real.log C)).add (entropy_limit x)
  apply le_of_tendsto_of_tendsto (entropy_limit y) (by simpa using lim)
  filter_upwards with k
  have h := Real.log_le_log (by exact_mod_cast positive y 0 k)
    (show (count y 0 k : ℝ) ≤ (C:ℝ)*(count x 0 k:ℝ) by exact_mod_cast cap k)
  rw [Real.log_mul (by positivity) (by exact_mod_cast (positive x 0 k).ne')] at h
  simpa [add_div] using div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)

/-- A nondegenerate integral linear relation with an integer constant preserves
the entropy of each individual digit expansion. -/
theorem relation_entropy (x y : ℝ) (a b z : ℤ) (ha : a ≠ 0) (hb : b ≠ 0)
    (rel : (b:ℝ)*y = a*x+z) : entropy y = entropy x := by
  apply le_antisymm
  · exact entropy_le_of_count x y _ (by positivity) (relation_count x y a b z hb rel 0)
  · have inv : (a:ℝ)*x=b*y+(-z:ℤ) := by push_cast; linarith only [rel]
    exact entropy_le_of_count y x _ (by positivity) (relation_count y x b a (-z) ha inv 0)

/-- Any nonzero rational dilation and any rational translation preserve exact
decimal word entropy, also at intermediate positive and zero entropy. -/
theorem affine_entropy (x : ℝ) (s t : ℚ) (hs : s ≠ 0) :
    entropy ((s:ℝ)*x+t) = entropy x := by
  let a : ℤ := s.num*t.den
  let b : ℤ := (s.den:ℤ)*t.den
  let z : ℤ := t.num*s.den
  have sn : s.num ≠ 0 := Rat.num_ne_zero.mpr hs
  have sd : (s.den:ℤ) ≠ 0 := by exact_mod_cast s.den_nz
  have td : (t.den:ℤ) ≠ 0 := by exact_mod_cast t.den_nz
  apply relation_entropy x _ a b z (mul_ne_zero sn td) (mul_ne_zero sd td)
  dsimp [a,b,z]; push_cast
  rw [Rat.cast_def s,Rat.cast_def t]
  have sd' : (s.den:ℝ) ≠ 0 := by exact_mod_cast s.den_nz
  have td' : (t.den:ℝ) ≠ 0 := by exact_mod_cast t.den_nz
  field_simp; ring

theorem sqrt_two_translate :
    entropy (Real.sqrt 2 - 7/9) = entropy (Real.sqrt 2) := by
  convert affine_entropy (Real.sqrt 2) 1 (-7/9) (by decide) using 1
  norm_num
  ring_nf


/-- Entropy of the numeric sum is bounded by the sum of the word entropies. -/
theorem entropy_sum_le (x y : ℝ) : entropy (x+y) ≤ entropy x + entropy y := by
  have right := (tendsto_const_div_atTop_nhds_zero_nat (Real.log 2)).add
    ((entropy_limit x).add (entropy_limit y))
  apply le_of_tendsto_of_tendsto (entropy_limit (x+y)) (by simpa using right)
  filter_upwards with k
  have h := Real.log_le_log (by exact_mod_cast positive (x+y) 0 k)
    (show (count (x+y) 0 k : ℝ) ≤ 2*(count x 0 k:ℝ)*(count y 0 k:ℝ) by
      exact_mod_cast sum_count x y 0 k)
  have px : (count x 0 k:ℝ) ≠ 0 := by exact_mod_cast (positive x 0 k).ne'
  have py : (count y 0 k:ℝ) ≠ 0 := by exact_mod_cast (positive y 0 k).ne'
  rw [Real.log_mul (mul_ne_zero (by norm_num) px) py,Real.log_mul (by norm_num) px] at h
  simpa [add_div,add_assoc] using div_le_div_of_nonneg_right h (Nat.cast_nonneg (α:=ℝ) k)

/-- Adding a zero-word-entropy real leaves any other real's exact word entropy unchanged. -/
theorem zero_entropy_translate (x z : ℝ) (hz : entropy z = 0) :
    entropy (x+z) = entropy x := by
  have neg : entropy (-z) = entropy z := by
    simpa using affine_entropy z (-1) 0 (by decide)
  apply le_antisymm
  · simpa [hz] using entropy_sum_le x z
  · simpa [neg,hz] using entropy_sum_le (x+z) (-z)

/-- Squaring the specific translated quadratic irrational gives another
nonzero rational affine image of it, so it has precisely the same entropy. -/
theorem translated_square_entropy :
    entropy ((Real.sqrt 2 - 7/9)^2) = entropy (Real.sqrt 2 - 7/9) := by
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have eq : (Real.sqrt 2-7/9)^2 = ((-14/9:ℚ):ℝ)*(Real.sqrt 2-7/9)+(113/81:ℚ) := by
    push_cast
    nlinarith
  rw [eq]
  exact affine_entropy _ _ _ (by norm_num)

/-- Above log 9 every one-digit word occurs arbitrarily late. -/
theorem digits_of_entropy_above_nine (x : ℝ) (high : Real.log 9 < entropy x)
    (d : Fin 10) (N : ℕ) : ∃ n ≥ N, radixBlock 10 n 1 x = (d.val:ℤ) := by
  classical
  let s := realDigitStream (Int.fract x)
  let w : Fin 1 → Fin 10 := fun _ => d
  by_contra miss
  have absent : w ∉ recurrentWords s 1 := by
    intro hw
    obtain ⟨i,hi,eq⟩ := (mem_filter.mp hw).2 N
    apply miss
    apply cell_mem.mp
    exact mem_image.mpr ⟨w,mem_filter.mpr ⟨mem_univ _,i,hi,eq⟩,by simp [w,wordValue]⟩
  have less := card_lt_card (ssubset_univ_iff.mpr (show recurrentWords s 1 ≠ univ by
    intro eq; exact absent (eq ▸ mem_univ w)))
  simp only [card_univ,Fintype.card_fun,Fintype.card_fin,pow_one] at less
  have le : (recurrentWords s 1).card ≤ 9 := by omega
  have upper := entropy_le_recurrent s 1 (by decide) (entropy_limit x)
  simp only [Nat.cast_one,one_mul] at upper
  have pos : 0 < (recurrentWords s 1).card := by
    by_contra! zero
    simp [Nat.le_zero.mp zero] at upper
    linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 9)]
  have monotone := Real.log_le_log (by exact_mod_cast pos)
    (show ((recurrentWords s 1).card:ℝ) ≤ 9 by exact_mod_cast le)
  exact (not_lt_of_ge (upper.trans monotone)) high

theorem seven_of_translate_entropy (high : Real.log 9 < entropy (Real.sqrt 2 - 7/9)) (N : ℕ) :
    ∃ n ≥ N, radixBlock 10 n 1 (Real.sqrt 2) = 7 := by
  rw [sqrt_two_translate] at high
  exact digits_of_entropy_above_nine (Real.sqrt 2) high 7 N

end
end DecimalBlocks.AffineEntropy
