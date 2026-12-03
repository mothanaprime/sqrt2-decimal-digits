import DecimalBlocks.MultiplierPacking
import DecimalBlocks.WordValue
import DecimalBlocks.LinearOrbit
import Mathlib.Data.Nat.Log

namespace DecimalBlocks

open Finset Filter
noncomputable section

/-- One common digit window suffices at a shift with a suitable rational approximation. -/
theorem word_windows_at (x : ℝ) (hx : 0 ≤ x) (n k : ℕ) (r : ℚ)
    (lo : 10^k < r.den) (hi : r.den ≤ 10*10^k)
    (close : |decimalTail x n-r| ≤ 1/((10*10^k:ℕ):ℝ)/r.den)
    (a : ℕ) (W : Finset (Fin k → Fin 10)) (S : Finset ℕ)
    (short : ∀ i ∈ S, i < 10^k)
    (allowed : ∀ i ∈ S, wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) k n ∈ W) :
    S.card ≤ 11*W.card := by
  classical
  have hH : 0 < 10^k := by positivity
  let f := fun i : ℕ => wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) k n
  have cover : S.toSet.MapsTo f W := by
    intro i hi
    exact allowed i hi
  have cap (w : Fin k → Fin 10) : (S.filter (fun i => f i=w)).card ≤ 11 := by
    apply cell_packing (10^k) a r (decimalTail x n) ((wordValue w:ℝ)/(10:ℝ)^k)
      hH lo hi (by simpa using close)
    intro i hi
    obtain ⟨mem,eq⟩ := Finset.mem_filter.mp hi
    have words := wordValue_digits (((a+i:ℕ):ℝ)*x) (mul_nonneg (by positivity) hx) n k
    change (wordValue (f i) : ℤ) = _ at words
    rw [eq] at words
    have incl := (radixBlock_mul_eq_iff_tail 10 n k (by decide) ((a+i:ℕ):ℤ)
                      ((wordValue w:ℕ):ℤ) x).mp (by simpa using words.symm)
    push_cast at incl ⊢
    refine ⟨short i mem, incl.1, ?_⟩
    rw [←add_div]
    exact incl.2
  calc S.card = ∑ w ∈ W, (S.filter (fun i => f i=w)).card := card_eq_sum_card_fiberwise cover
       _ ≤ ∑ _ ∈ W, 11 := sum_le_sum (fun w _ => cap w)
       _ = 11*W.card := by simp [Nat.mul_comm]

/-- At most 11 times the number of allowed words among the multipliers in any
interval of length 10^k can have all their sufficiently late k-blocks allowed. -/
theorem exceptional_word_windows (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (a k : ℕ) (W : Finset (Fin k → Fin 10)) (S : Finset ℕ)
    (short : ∀ i ∈ S, i < 10^k)
    (allowed : ∀ i ∈ S, ∀ᶠ n : ℕ in atTop,
      wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) k n ∈ W) :
    S.card ≤ 11*W.card := by
  classical
  obtain ⟨N,hN⟩ := eventually_atTop.mp ((S.eventually_all).2 allowed)
  have hH : 0 < 10^k := by positivity
  obtain ⟨n,hn,r,lo,hi,close⟩ := decimalTail_linear_approximation (10^k) hH irr N
  exact word_windows_at x hx n k r lo hi close a W S short (hN n hn)

/-- The words of length k over the nine digits different from d. -/
noncomputable def digitFreeWords (k : ℕ) (d : Fin 10) : Finset (Fin k → Fin 10) :=
  Finset.univ.image (fun (u : Fin k → {v : Fin 10 // v ≠ d}) (j : Fin k) => (u j).val)

theorem digitFreeWords_card (k : ℕ) (d : Fin 10) : (digitFreeWords k d).card = 9^k := by
  classical
  have alphabet : Fintype.card {v : Fin 10 // v ≠ d} = 9 := by simp
  have inj : Function.Injective (fun (u : Fin k → {v : Fin 10 // v ≠ d}) (j : Fin k) =>
      (u j).val) := fun _ _ eq => funext (fun j => Subtype.ext (congrFun eq j))
  simp [digitFreeWords,Finset.card_image_of_injective _ inj,Fintype.card_fun,alphabet]

theorem mem_digitFreeWords {k : ℕ} {d : Fin 10} {u : Fin k → Fin 10}
    (h : ∀ j, u j ≠ d) : u ∈ digitFreeWords k d :=
  Finset.mem_image.mpr ⟨fun j => ⟨u j,h j⟩,Finset.mem_univ _,rfl⟩

/-- For a prescribed digit d the exceptional count is at most 11·9^k,
uniformly in the starting point of the multiplier interval. -/
theorem exceptional_digit_windows (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (a k : ℕ) (d : Fin 10) (S : Finset ℕ) (short : ∀ i ∈ S, i < 10^k)
    (avoid : ∀ i ∈ S, ∀ᶠ n : ℕ in atTop,
      realDigitStream (((a+i:ℕ):ℝ)*x) n ≠ d) :
    S.card ≤ 11*9^k := by
  classical
  rw [←digitFreeWords_card k d]
  apply exceptional_word_windows x hx irr a k (digitFreeWords k d) S short
  intro i hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (avoid i hi)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  exact mem_digitFreeWords (fun j => hN (n+j.val) (by omega))

/-- Length-k decimal words omitting the target w at every possible offset,
including overlapping occurrences. -/
noncomputable def avoidingWords (k l : ℕ) (w : Fin l → Fin 10) :
    Finset (Fin k → Fin 10) := by
  classical
  exact Finset.univ.filter (fun v => ∀ j : ℕ, ∀ h : j+l ≤ k,
    (fun u : Fin l => v ⟨j+u.val,by have := u.isLt; omega⟩) ≠ w)

/-- The window bound with the exact number of words avoiding w, with overlaps. -/
theorem exceptional_avoiding_windows (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (a k l : ℕ) (w : Fin l → Fin 10) (S : Finset ℕ)
    (short : ∀ i ∈ S, i < 10^k)
    (avoid : ∀ i ∈ S, ∀ᶠ n : ℕ in atTop,
      wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) l n ≠ w) :
    S.card ≤ 11*(avoidingWords k l w).card := by
  classical
  apply exceptional_word_windows x hx irr a k _ S short
  intro i hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (avoid i hi)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => Finset.mem_filter.mpr ⟨Finset.mem_univ _,?_⟩⟩
  intro j hj
  have hjn := hN (n+j) (by omega)
  intro eq
  apply hjn
  funext u
  simpa [wordAt,Nat.add_assoc] using congrFun eq u

/-- For a forbidden nonempty word of length l, partition a length t*l window
into t disjoint words. Each has at most 10^l-1 possible values. -/
theorem exceptional_block_windows (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (a l t : ℕ) (hl : 0 < l) (w : Fin l → Fin 10) (S : Finset ℕ)
    (short : ∀ i ∈ S, i < 10^(t*l))
    (avoid : ∀ i ∈ S, ∀ᶠ n : ℕ in atTop,
      wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) l n ≠ w) :
    S.card ≤ 11*(10^l-1)^t := by
  classical
  let otherWords := {v : Fin l → Fin 10 // v ≠ w}
  let flatten := fun (u : Fin t → otherWords) (j : Fin (t*l)) =>
    (u ⟨j.val/l,(Nat.div_lt_iff_lt_mul hl).mpr j.isLt⟩).val ⟨j.val%l,Nat.mod_lt _ hl⟩
  let W := Finset.univ.image flatten
  have HW : W.card ≤ (10^l-1)^t := by
    have alphabet : Fintype.card otherWords = 10^l-1 := by
      change Fintype.card {v : Fin l → Fin 10 // ¬ v=w} = 10^l-1
      simp [Fintype.card_fun]
    calc W.card ≤ _ := Finset.card_image_le
         _ = (10^l-1)^t := by simp [Fintype.card_fun,alphabet]
  apply (exceptional_word_windows x hx irr a (t*l) W S short ?_).trans (Nat.mul_le_mul_left 11 HW)
  intro i hi
  obtain ⟨N,hN⟩ := eventually_atTop.mp (avoid i hi)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ?_⟩
  let digits := realDigitStream (((a+i:ℕ):ℝ)*x)
  let u : Fin t → otherWords := fun j => ⟨wordAt digits l (n+l*j.val),hN _ (by omega)⟩
  apply Finset.mem_image.mpr
  refine ⟨u,Finset.mem_univ _,?_⟩
  funext j
  change digits (n + l * (j.val/l) + j.val%l) = digits (n+j.val)
  rw [Nat.add_assoc,Nat.div_add_mod]

/-- Uniform upper Banach density zero of multipliers eventually avoiding a
fixed word. The interval threshold is uniform in x as well as its start. -/
theorem exceptional_block_density_zero (l : ℕ) (hl : 0 < l) (w : Fin l → Fin 10)
    (ε : ℝ) (hε : 0 < ε) :
    ∃ H₀ : ℕ, ∀ H ≥ H₀, ∀ a : ℕ, ∀ x : ℝ, 0 ≤ x → Irrational x →
    ∀ S : Finset ℕ, (∀ i ∈ S, i < H) →
      (∀ i ∈ S, ∀ᶠ n : ℕ in atTop, wordAt (realDigitStream (((a+i:ℕ):ℝ)*x)) l n ≠ w) →
      (S.card : ℝ) < ε*H := by
  let q := 10^l
  have hq : 1 < q := by dsimp [q]; exact one_lt_pow₀ (by decide) (by omega)
  have hqR : (1:ℝ)<q := by exact_mod_cast hq
  let s := ((q:ℝ)-1)/q
  have hd : 0 < (q:ℝ)-1 := by linarith
  have hs0 : 0 ≤ s := div_nonneg hd.le (Nat.cast_nonneg _)
  have hs1 : s < 1 := by dsimp [s]; rw [div_lt_one (by linarith)]; linarith
  have hC : 0 < 11*((q:ℝ)-1) := mul_pos (by norm_num) hd
  obtain ⟨t,ht⟩ := exists_pow_lt_of_lt_one (div_pos hε hC) hs1
  refine ⟨q^t,fun H big a x hx irr S short avoid => ?_⟩
  let k := Nat.log q H
  have kh : q^k ≤ H := Nat.pow_log_le_self _ (by
    have : 0 < q^t := by positivity
    omega)
  have Hk : H < 10^((k+1)*l) := by
    rw [Nat.mul_comm (k+1) l,pow_mul]
    exact Nat.lt_pow_succ_log_self hq H
  have cap := exceptional_block_windows x hx irr a l (k+1) hl w S
    (fun i hi => (short i hi).trans Hk) avoid
  have capR : (S.card:ℝ) ≤ 11*((q:ℝ)-1)^(k+1) := by
    change S.card ≤ 11*(q-1)^(k+1) at cap
    rw [←Nat.cast_one (R:=ℝ), ←Nat.cast_sub (by omega : 1 ≤ q)]
    exact_mod_cast cap
  have small : s^k < ε/(11*((q:ℝ)-1)) :=
    (pow_le_pow_of_le_one hs0 hs1.le (Nat.le_log_of_pow_le hq big)).trans_lt ht
  have scaled := (lt_div_iff₀ hC).mp small
  have key : 11*((q:ℝ)-1)^(k+1) < ε*(q:ℝ)^k := by
    dsimp [s] at scaled
    rw [div_pow] at scaled
    have posQ : 0 < (q:ℝ)^k := by positivity
    rw [div_mul_eq_mul_div,div_lt_iff₀ posQ] at scaled
    rw [pow_succ]
    linarith only [scaled]
  exact capR.trans_lt (key.trans_le (mul_le_mul_of_nonneg_left (by exact_mod_cast kh) hε.le))

end
end DecimalBlocks
