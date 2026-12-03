import Mathlib.Data.Real.Irrational
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic

namespace DecimalBlocks.LowerReal

noncomputable section

/-- The indicator of the square indices in a base-100 expansion. -/
def squareBit (n : ℕ) : ℕ := by
  classical
  exact if ∃ a : ℕ, a*a=n then 1 else 0

private theorem squareBit_le (n : ℕ) : squareBit n ≤ 1 := by
  classical
  unfold squareBit
  split <;> omega

private theorem squareBit_sq (a : ℕ) : squareBit (a*a) = 1 := by
  classical
  simp [squareBit, show ∃ k : ℕ, k*k=a*a from ⟨a,rfl⟩]

/-- The base-100 tail beginning at index s. -/
def tail (s : ℕ) : ℝ := ∑' i : ℕ, (squareBit (s+i) : ℝ) * (1/100 : ℝ)^(i+1)

private theorem geom : Summable (fun i : ℕ => (1/100 : ℝ)^(i+1)) := by
  simp_rw [pow_succ]
  exact (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_right _

private theorem bitSummable (s : ℕ) :
    Summable (fun i : ℕ => (squareBit (s+i) : ℝ) * (1/100 : ℝ)^(i+1)) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ geom
  intro i
  have h : (squareBit (s+i):ℝ) ≤ 1 := by exact_mod_cast squareBit_le _
  simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ (1/100 : ℝ)^(i+1) by positivity)

private theorem tail_nonneg (s : ℕ) : 0 ≤ tail s := by
  apply tsum_nonneg
  intro i
  positivity

private theorem tail_bound (s : ℕ) : tail s ≤ 1/99 := by
  calc
    tail s ≤ ∑' i:ℕ, (1/100:ℝ)^(i+1) := by
      apply (bitSummable s).tsum_le_tsum _ geom
      intro i
      have h : (squareBit (s+i):ℝ) ≤ 1 := by exact_mod_cast squareBit_le _
      simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ (1/100:ℝ)^(i+1) by positivity)
    _ = 1/99 := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
      norm_num

private theorem tail_shift (s : ℕ) :
    100 * tail s = squareBit s + tail (s+1) := by
  rw [tail, (bitSummable s).tsum_eq_zero_add]
  simp only [Nat.add_zero, zero_add, pow_one]
  rw [mul_add]
  have h : 100 * (∑' i : ℕ, (squareBit (s+(i+1)) : ℝ) * (1/100 : ℝ)^((i+1)+1)) =
      tail (s+1) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    have hi : s+(i+1)=(s+1)+i := by omega
    rw [hi, pow_succ]
    ring
  rw [h]
  ring

/-- Every base-100 shift splits as its integer prefix plus its real tail. -/
private theorem shift_prefix (s : ℕ) :
    ∃ q : ℕ, (100:ℝ)^s * tail 0 = q + tail s := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨100*q + squareBit s,?_⟩
    rw [pow_succ]
    push_cast
    calc
      (100:ℝ)^s*100*tail 0 = 100*((100:ℝ)^s*tail 0) := by ring
      _ = _ := by rw [hq, mul_add, tail_shift]; ring

/-- The explicit witness has decimal 02 in exactly the square-indexed pairs and 00 elsewhere. -/
def witness : ℝ := 2 * tail 0

private theorem tail_pos (s : ℕ) : 0 < tail s := by
  have hs : s ≤ (s+1)*(s+1) := by nlinarith
  apply (bitSummable s).tsum_pos (fun _ => by positivity) ((s+1)*(s+1)-s)
  have hidx : s+((s+1)*(s+1)-s)=(s+1)*(s+1) := by omega
  rw [hidx, squareBit_sq]
  positivity

private theorem nonsquare_gap (a t : ℕ) (ht : t < a) :
    squareBit (a*a+1+t) = 0 := by
  classical
  have hx : ¬ ∃ b : ℕ, b*b=a*a+1+t := by
    rintro ⟨b,hb⟩
    by_cases hle : b ≤ a
    · have h := Nat.mul_le_mul hle hle
      omega
    · have hlt : a+1 ≤ b := by omega
      have h := Nat.mul_le_mul hlt hlt
      simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul] at h
      omega
  simp [squareBit,hx]

private theorem scale_across_gap (a k : ℕ) (hk : k ≤ a) :
    (100:ℝ)^k * tail (a*a+1) = tail (a*a+1+k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hlt : k < a := by omega
    calc
      (100:ℝ)^(k+1)*tail (a*a+1) = 100*((100:ℝ)^k*tail (a*a+1)) := by rw [pow_succ]; ring
      _ = 100*tail (a*a+1+k) := by rw [ih hlt.le]
      _ = _ := by rw [tail_shift, nonsquare_gap a k hlt]; simp [Nat.add_assoc]

private theorem tail_zero_irrational : Irrational (tail 0) := by
  rintro ⟨r,hr⟩
  let a : ℕ := r.den
  let s := a*a+1
  obtain ⟨q,hq⟩ := shift_prefix s
  have ha : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hrat : tail 0 * (r.den:ℝ) = (r.num:ℝ) := by
    rw [← hr, Rat.cast_def]
    field_simp
  let z : ℤ := (100:ℤ)^s*r.num - (q:ℤ)*(r.den:ℤ)
  have hz : (z:ℝ) = tail s*r.den := by
    dsimp [z]
    push_cast
    calc
      (100:ℝ)^s * (r.num:ℝ) - q*(r.den:ℝ) =
          ((100:ℝ)^s*tail 0 - q)*(r.den:ℝ) := by rw [← hrat]; ring
      _ = _ := by rw [hq]; ring
  have hzpos : (0:ℝ) < (z:ℝ) := by rw [hz]; exact mul_pos (tail_pos s) ha
  have hp : (a:ℝ) < (100:ℝ)^a := by
    exact_mod_cast (Nat.lt_two_pow_self (n := a)).trans_le
      (Nat.pow_le_pow_left (by decide : 2 ≤ 100) a)
  have hscaled := scale_across_gap a a le_rfl
  have hb := tail_bound (a*a+1+a)
  have hsmall : (z:ℝ) < 1 := by
    rw [hz, mul_comm]
    calc
      (r.den:ℝ)*tail s < (100:ℝ)^a*tail s := mul_lt_mul_of_pos_right hp (tail_pos s)
      _ = tail (a*a+1+a) := hscaled
      _ < 1 := by linarith
  have hzpos' : (0:ℤ) < z := by exact_mod_cast hzpos
  have hsmall' : z < (1:ℤ) := by exact_mod_cast hsmall
  omega

theorem witness_irrational : Irrational witness := by
  simpa [witness] using tail_zero_irrational.natCast_mul (m:=2) (by decide)

theorem witness_pos : 0 < witness := by
  unfold witness
  exact mul_pos (by norm_num) (tail_pos 0)

/-- Zero-based decimal digit index; position zero is the first digit after the point. -/
def decimalDigit (x : ℝ) (n : ℕ) : ℕ := ⌊(10:ℝ)^(n+1)*x⌋₊ % 10

/-- For the one fixed irrational witness, no positive multiplier through 34
ever produces digit 7 in any fractional decimal position. -/
theorem witness_multiples_avoid_seven (m : ℕ) (hm : m ≤ 34) (n : ℕ) :
    decimalDigit (m*witness) n ≠ 7 := by
  let k := (n+1)/2
  obtain ⟨q,hq⟩ := shift_prefix k
  have hnon : 0 ≤ (2*m:ℝ)*tail k := mul_nonneg (by positivity) (tail_nonneg k)
  have hbound : (2*m:ℝ)*tail k ≤ 68/99 := by
    have hmr : (2*m:ℝ) ≤ 68 := by exact_mod_cast (show 2*m ≤ 68 by omega)
    calc (2*m:ℝ)*tail k ≤ 68*(1/99) := mul_le_mul hmr (tail_bound k) (tail_nonneg k) (by norm_num)
         _ = _ := by norm_num
  have hpow : (10:ℝ)^(2*k)=(100:ℝ)^k := by rw [pow_mul]; norm_num
  have hprefix : (10:ℝ)^(2*k)* ((m:ℝ)*witness) = (2*m*q : ℕ) + (2*m:ℝ)*tail k := by
    rw [hpow,witness]
    push_cast
    calc _ = (2*m:ℝ)*((100:ℝ)^k*tail 0) := by ring
         _ = _ := by rw [hq]; ring
  have hcases : n+1=2*k ∨ n+1=2*k+1 := by dsimp [k]; omega
  unfold decimalDigit
  rcases hcases with he | ho
  · rw [he,hprefix,add_comm,Nat.floor_add_natCast hnon]
    have hf : ⌊(2*m:ℝ)*tail k⌋₊ = 0 := (Nat.floor_eq_iff hnon).mpr ⟨by simpa using hnon, by norm_num; linarith⟩
    rw [hf, Nat.zero_add, Nat.mul_assoc]
    omega
  · rw [ho,pow_succ]
    have hx : (10:ℝ)^(2*k)*10*((m:ℝ)*witness) =
        10*((2*m:ℝ)*tail k) + (10*(2*m*q):ℕ) := by
      calc _ = 10*((10:ℝ)^(2*k)*((m:ℝ)*witness)) := by ring
           _ = _ := by rw [hprefix]; push_cast; ring
    rw [hx,Nat.floor_add_natCast (show 0 ≤ 10*((2*m:ℝ)*tail k) by positivity)]
    have hf : ⌊10*((2*m:ℝ)*tail k)⌋₊ < 7 :=
      (Nat.floor_lt (by positivity)).mpr (by norm_num; linarith)
    omega

theorem exists_irrational_lower_witness :
    ∃ x : ℝ, 0 < x ∧ Irrational x ∧ ∀ m : ℕ, m ≤ 34 →
      ∀ n : ℕ, decimalDigit (m*x) n ≠ 7 :=
  ⟨witness, witness_pos, witness_irrational, witness_multiples_avoid_seven⟩

end
end DecimalBlocks.LowerReal
