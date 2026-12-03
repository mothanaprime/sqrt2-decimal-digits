import DecimalBlocks.SingleOrbitLanguage
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic

namespace DecimalBlocks.EntropyTools

/-- Parity of the exponent of two in n+1, indexed from zero. -/
def layerBit (n : ℕ) : Bool :=
  if n % 2 = 0 then false else !(layerBit (n / 2))
termination_by n
decreasing_by apply Nat.div_lt_self <;> omega

private theorem bit_even (a : ℕ) : layerBit (2*a) = false := by
  rw [layerBit]; simp

private theorem bit_odd (a : ℕ) : layerBit (2*a+1) = !(layerBit a) := by
  rw [layerBit]
  simp [Nat.mul_add_div, Nat.mul_comm 2 a]
  congr 1; omega

/-- A shift whose odd part is 2*m+1 changes a layer marker within 4*2^a places. -/
theorem layer_mismatch (a m i : ℕ) :
    ∃ t < 4*2^a, layerBit (i+t) ≠ layerBit (i+2^a*(2*m+1)+t) := by
  induction a generalizing i with
  | zero =>
    let t := (5-i%4)%4
    have ht : t < 4 := Nat.mod_lt _ (by decide)
    have pos : (i+t)%4=1 := by dsimp [t]; omega
    let b := (i+t)/4
    have rep : i+t=4*b+1 := by dsimp [b]; omega
    refine ⟨t, by simpa using ht, ?_⟩
    simp only [pow_zero,one_mul]
    rw [show i+(2*m+1)+t=2*(2*b+m+1) by omega,
      rep,show 4*b+1=2*(2*b)+1 by omega,bit_odd,bit_even,bit_even]
    decide
  | succ a ih =>
    let u := i/2
    let e := 1-i%2
    have oddpos : i+e=2*u+1 := by dsimp [u,e]; omega
    have eb : e≤1 := by dsimp [e]; omega
    obtain ⟨t,ht,h⟩ := ih u
    refine ⟨e+2*t, by rw [pow_succ]; omega, ?_⟩
    rw [show i+(e+2*t) = 2*(u+t)+1 by omega,bit_odd,
      show i+2^(a+1)*(2*m+1)+(e+2*t) = 2*(u+2^a*(2*m+1)+t)+1 by
        rw [pow_succ]; nlinarith only [oddpos],bit_odd]
    simpa using h

/-- Every sufficiently long coincidence identifies the same residue class of
the two starting positions, for every prescribed dyadic modulus. -/
theorem matching_layers_align (M k i j : ℕ) (ij : i<j) (hk : 2^(M+1)≤k)
    (same : ∀ t < k, layerBit (i+t) = layerBit (j+t)) : 2^M ∣ j-i := by
  obtain ⟨a,b,⟨m,hm⟩,hd⟩ := Nat.exists_eq_two_pow_mul_odd (n:=j-i) (by omega)
  by_cases ha : M≤a
  · rw [hd]
    exact dvd_mul_of_dvd_left (pow_dvd_pow 2 ha) b
  · obtain ⟨t,ht,ne⟩ := layer_mismatch a m i
    have hpow : 2^(a+2) ≤ 2^(M+1) := Nat.pow_le_pow_right (by decide) (by omega)
    rw [pow_add] at hpow
    have bound : t<k := by norm_num at hpow; omega
    have jeq : j=i+2^a*(2*m+1) := by rw [←hm,←hd]; omega
    exact (ne (by simpa [←jeq] using same t bound)).elim

open Finset Filter SingleOrbitLanguage
open scoped Topology

/-- The product of the independent rotation languages has quadratic log
size at a dyadic word length. -/
theorem dyadic_product_bounds (M : ℕ) :
    2^(M.choose 2) ≤ ∏ j ∈ range M,(2^j+1 : ℕ) ∧
    (∏ j ∈ range M,(2^j+1 : ℕ)) ≤ 2^(M.choose 2+M) := by
  induction M with
  | zero => simp
  | succ M ih =>
    have choose : (M+1).choose 2 = M.choose 2+M := by
      rw [Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]
    have hi : 2^M+1 ≤ (2:ℕ)^(M+1) := by
      rw [pow_succ]; have := Nat.one_le_pow M 2 (by decide); omega
    rw [choose,prod_range_succ]
    constructor
    · rw [pow_add]
      exact Nat.mul_le_mul ih.1 (by omega)
    · calc _ ≤ 2^(M.choose 2+M) * 2^(M+1) := Nat.mul_le_mul ih.2 hi
           _ = _ := (pow_add 2 _ _).symm

/-- Exponentially many distinct windows in each linearly growing window
size imply positive entropy for the actual digit stream. -/
theorem block_separation_entropy (s : DigitStream) (D : ℕ) (dpos : 0<D) (h : ℝ)
    (ent : Tendsto (fun k : ℕ => Real.log (tailWords s 0 k).card/k) atTop (𝓝 h))
    (distinct : ∀ᶠ k : ℕ in atTop, Set.InjOn (wordAt s (k*D)) (range (2^k))) :
    Real.log 2 / D ≤ h := by
  classical
  have subseq : Tendsto (fun k : ℕ => k*D) atTop atTop :=
    tendsto_atTop_mono (fun k => Nat.le_mul_of_pos_right k dpos) tendsto_id
  apply ge_of_tendsto (ent.comp subseq)
  filter_upwards [distinct,eventually_gt_atTop (0:ℕ)] with k inj kp
  have subset : (range (2^k)).image (wordAt s (k*D)) ⊆ tailWords s 0 (k*D) := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    exact mem_filter.mpr ⟨mem_univ _,i,Nat.zero_le _,rfl⟩
  have bound := card_le_card subset
  rw [card_image_of_injOn inj,card_range] at bound
  have realBound : (2:ℝ)^k ≤ (tailWords s 0 (k*D)).card := by exact_mod_cast bound
  have val := Real.log_le_log (by positivity) realBound
  rw [Real.log_pow] at val
  change Real.log 2 / (D:ℝ) ≤ Real.log (tailWords s 0 (k*D)).card / (k*D:ℕ)
  rw [Nat.cast_mul, div_le_div_iff₀ (by exact_mod_cast dpos) (by positivity)]
  calc _ = (k*Real.log 2)*(D:ℝ) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_right val (by positivity)

end DecimalBlocks.EntropyTools
