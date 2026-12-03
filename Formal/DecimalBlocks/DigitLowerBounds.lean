import DecimalBlocks.Complement
import DecimalBlocks.LowerReal

namespace DecimalBlocks

noncomputable section

open LowerReal (squareBit)

/-- A square-indexed binary-marker expansion in a positional base B. -/
def squareTail (B s : ℕ) : ℝ :=
  ∑' i : ℕ, (squareBit (s+i) : ℝ) * (1/(B:ℝ))^(i+1)

private theorem marker_le_one (n : ℕ) : squareBit n ≤ 1 := by
  classical
  unfold squareBit
  split <;> omega

private theorem sqrt_geom (B : ℕ) (hB : 3 ≤ B) :
    Summable (fun i : ℕ => (1/(B:ℝ))^(i+1)) := by
  have h : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
  simp_rw [pow_succ]
  exact (summable_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr h)).mul_right _

private theorem marker_summable (B s : ℕ) (hB : 3 ≤ B) :
    Summable (fun i : ℕ => (squareBit (s+i):ℝ) * (1/(B:ℝ))^(i+1)) := by
  apply Summable.of_nonneg_of_le (fun _ => by positivity) _ (sqrt_geom B hB)
  intro i
  have h : (squareBit (s+i):ℝ) ≤ 1 := by exact_mod_cast marker_le_one _
  simpa using mul_le_mul_of_nonneg_right h (show 0 ≤ (1/(B:ℝ))^(i+1) by positivity)

theorem squareTail_bounds (B s : ℕ) (hB : 3 ≤ B) :
    0 ≤ squareTail B s ∧ squareTail B s ≤ 1/((B:ℝ)-1) := by
  have h : 1 < (B:ℝ) := by exact_mod_cast (show 1 < B by omega)
  constructor
  · apply tsum_nonneg; intro i; positivity
  calc
    squareTail B s ≤ ∑' i:ℕ, (1/(B:ℝ))^(i+1) := by
      apply (marker_summable B s hB).tsum_le_tsum _ (sqrt_geom B hB)
      intro i
      have bit : (squareBit (s+i):ℝ) ≤ 1 := by exact_mod_cast marker_le_one _
      simpa using mul_le_mul_of_nonneg_right bit (show 0 ≤ (1/(B:ℝ))^(i+1) by positivity)
    _ = _ := by
      simp_rw [pow_succ]
      rw [tsum_mul_right, tsum_geometric_of_lt_one (by positivity) ((div_lt_one (by positivity)).mpr h)]
      have hb0 : (B:ℝ) ≠ 0 := by linarith
      have h1 : 1 - 1/(B:ℝ) = ((B:ℝ)-1)/(B:ℝ) := by field_simp
      rw [h1]
      field_simp [hb0, show (B:ℝ)-1 ≠ 0 by linarith]
      ring

theorem squareTail_shift (B s : ℕ) (hB : 3 ≤ B) :
    (B:ℝ)*squareTail B s = squareBit s + squareTail B (s+1) := by
  have h : (B:ℝ) ≠ 0 := by exact_mod_cast (show B ≠ 0 by omega)
  rw [squareTail, (marker_summable B s hB).tsum_eq_zero_add]
  simp only [Nat.add_zero, pow_one, mul_add]
  have sh : (B:ℝ)*(∑' i:ℕ, (squareBit (s+(i+1)):ℝ)*(1/(B:ℝ))^((i+1)+1)) =
      squareTail B (s+1) := by
    rw [← tsum_mul_left]
    apply tsum_congr
    intro i
    rw [show s+(i+1)=s+1+i by omega, pow_succ]
    field_simp
    ring
  rw [sh]
  field_simp

theorem squareTail_prefix (B s : ℕ) (hB : 3 ≤ B) :
    ∃ q : ℕ, (B:ℝ)^s * squareTail B 0 = q + squareTail B s := by
  induction s with
  | zero => exact ⟨0,by simp⟩
  | succ s ih =>
    obtain ⟨q,hq⟩ := ih
    refine ⟨B*q + squareBit s,?_⟩
    rw [pow_succ]; push_cast
    calc _ = (B:ℝ)*((B:ℝ)^s*squareTail B 0) := by ring
         _ = _ := by rw [hq, mul_add, squareTail_shift B s hB]; ring

theorem squareTail_pos (B s : ℕ) (hB : 3 ≤ B) : 0 < squareTail B s := by
  classical
  have hs : s ≤ (s+1)*(s+1) := by nlinarith
  have hbpos : 0 < (B:ℝ) := by exact_mod_cast (show 0 < B by omega)
  apply (marker_summable B s hB).tsum_pos (fun _ => by positivity) ((s+1)*(s+1)-s)
  rw [show s+((s+1)*(s+1)-s)=(s+1)*(s+1) by omega]
  simp [squareBit, show ∃ a, a*a=(s+1)*(s+1) from ⟨s+1,rfl⟩]
  positivity

private theorem zero_gap (a t : ℕ) (ht : t < a) : squareBit (a*a+1+t)=0 := by
  classical
  have no : ¬ ∃ j : ℕ, j*j=a*a+1+t := by
    rintro ⟨j,hj⟩
    by_cases hja : j ≤ a
    · have := Nat.mul_le_mul hja hja; omega
    · have h : a+1 ≤ j := by omega
      have h' := Nat.mul_le_mul h h
      simp only [Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one] at h'
      omega
  simp [squareBit,no]

private theorem across_gap (B a j : ℕ) (hB : 3 ≤ B) (hj : j ≤ a) :
    (B:ℝ)^j * squareTail B (a*a+1) = squareTail B (a*a+1+j) := by
  induction j with
  | zero => simp
  | succ j ih =>
    calc (B:ℝ)^(j+1)*_ = B*((B:ℝ)^j*squareTail B (a*a+1)) := by rw [pow_succ]; ring
         _ = _ := by rw [ih (by omega),squareTail_shift B _ hB,zero_gap a j (by omega)]
                     simp [Nat.add_assoc]

/-- Every square-marker expansion in base B ≥ 3 is irrational. -/
theorem squareTail_irrational (B : ℕ) (hB : 3 ≤ B) : Irrational (squareTail B 0) := by
  rintro ⟨r,hr⟩
  let a := r.den
  let s := a*a+1
  obtain ⟨q,hq⟩ := squareTail_prefix B s hB
  have ha : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hrat : squareTail B 0 * (r.den:ℝ) = (r.num:ℝ) := by
    rw [← hr, Rat.cast_def]; field_simp
  let z : ℤ := (B:ℤ)^s*r.num - (q:ℤ)*(r.den:ℤ)
  have hz : (z:ℝ) = squareTail B s*r.den := by
    dsimp [z]; push_cast
    calc (B:ℝ)^s*(r.num:ℝ)-q*(r.den:ℝ) =
        ((B:ℝ)^s*squareTail B 0-q)*(r.den:ℝ) := by rw [← hrat]; ring
         _ = _ := by rw [hq]; ring
  have hzpos : (0:ℝ) < (z:ℝ) := by rw [hz]; exact mul_pos (squareTail_pos B s hB) ha
  have hp : (a:ℝ) < (B:ℝ)^a := by
    exact_mod_cast (Nat.lt_two_pow_self (n := a)).trans_le
      (Nat.pow_le_pow_left (by omega : 2 ≤ B) a)
  have hscaled := across_gap B a a hB le_rfl
  have hb := (squareTail_bounds B (a*a+1+a) hB).2
  have hreal : (3:ℝ) ≤ B := by exact_mod_cast hB
  have hsmall : (z:ℝ) < 1 := by
    rw [hz,mul_comm]
    calc (r.den:ℝ)*squareTail B s < (B:ℝ)^a*squareTail B s :=
           mul_lt_mul_of_pos_right hp (squareTail_pos B s hB)
         _ = squareTail B (a*a+1+a) := hscaled
         _ < 1 := hb.trans_lt ((div_lt_one (by linarith)).mpr (by linarith))
  have hzpos' : (0:ℤ) < z := by exact_mod_cast hzpos
  have hsmall' : z < (1:ℤ) := by exact_mod_cast hsmall
  omega

private theorem decimalPrefix_drop (x : ℝ) (n j : ℕ) :
    decimalPrefix x (n+j) / 10^j = decimalPrefix x n := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Nat.add_succ,pow_succ',←Nat.div_div_eq_div_mul,decimalPrefix_succ_div]
    exact ih

/-- Every digit of t times the base-10000 marker real is the corresponding
digit of the four-place integer t or zero, with leading zeroes included. -/
theorem squareTail_four_digit (t n : ℕ) (ht : t < 9999) :
    radixBlock 10 n 1 ((t:ℝ)*squareTail 10000 0) =
      ((((t*squareBit (n/4))/10^(3-n%4))%10 : ℕ) : ℤ) := by
  let s := n/4
  let j := 3-n%4
  have hj : j < 4 := by dsimp [j]; omega
  have idx : n+1+j = 4*s+4 := by dsimp [s,j]; omega
  obtain ⟨q,hq⟩ := squareTail_prefix 10000 s (by decide)
  have shift := squareTail_shift 10000 s (by decide)
  norm_num at hq shift
  have hnon : 0 ≤ (t:ℝ)*squareTail 10000 (s+1) :=
    mul_nonneg (by positivity) (squareTail_bounds 10000 _ (by decide)).1
  have hb := (squareTail_bounds 10000 (s+1) (by decide)).2
  have hmax : (t:ℝ) < 9999 := by exact_mod_cast ht
  have small : (t:ℝ)*squareTail 10000 (s+1) < 1 := by
    calc _ ≤ (t:ℝ)*(1/((10000:ℝ)-1)) := mul_le_mul_of_nonneg_left hb (by positivity)
         _ < _ := by linarith
  have split : (10:ℝ)^(4*s+4)*((t:ℝ)*squareTail 10000 0) =
      ((10000*(t*q)+t*squareBit s : ℕ):ℝ) + (t:ℝ)*squareTail 10000 (s+1) := by
    push_cast
    rw [pow_add,pow_mul]
    norm_num
    calc _ = (t:ℝ)*10000*((10000:ℝ)^s*squareTail 10000 0) := by ring
         _ = _ := by rw [hq]; linear_combination (t:ℝ)*shift
  have floorEq : decimalPrefix ((t:ℝ)*squareTail 10000 0) (4*s+4) =
      10000*(t*q)+t*squareBit s := by
    unfold decimalPrefix
    rw [split,add_comm,Nat.floor_add_natCast hnon]
    have hz : ⌊(t:ℝ)*squareTail 10000 (s+1)⌋₊ = 0 := by
      exact (Nat.floor_eq_iff hnon).mpr ⟨by simpa using hnon,by simpa using small⟩
    simp [hz]
  have hx : 0 ≤ (t:ℝ)*squareTail 10000 0 :=
    mul_nonneg (by positivity) (squareTail_bounds 10000 _ (by decide)).1
  rw [radixBlock_eq_prefix_mod 10 n 1 (by decide) _ hx]
  change ((decimalPrefix ((t:ℝ)*squareTail 10000 0) (n+1)%10 : ℕ):ℤ) = _
  rw [←decimalPrefix_drop ((t:ℝ)*squareTail 10000 0) (n+1) j,idx,floorEq]
  change (((10000*(t*q)+t*squareBit s)/10^j%10:ℕ):ℤ) = ((t*squareBit s/10^j%10:ℕ):ℤ)
  have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 := by omega
  rcases cases with h|h|h|h <;> rw [h] <;> norm_num <;> omega

/-- A finite check of the four digits for each multiplier constructs a single
irrational real whose multiples up to M avoid d at all starting positions. -/
theorem exists_squareTail_digit_witness (a d M : ℕ) (ha : 0<a) (hd : 0<d)
    (hsize : M*a<9999)
    (check : ∀ m : Fin (M+1), ∀ j : Fin 4, ((m.val*a)/10^j.val)%10 ≠ d) :
    ∃ x : ℝ, 0<x ∧ Irrational x ∧ ∀ m : ℕ, m≤M → ∀ n : ℕ,
      radixBlock 10 n 1 ((m:ℝ)*x) ≠ (d:ℤ) := by
  refine ⟨(a:ℝ)*squareTail 10000 0, mul_pos (by positivity) (squareTail_pos 10000 0 (by decide)),
    (squareTail_irrational 10000 (by decide)).natCast_mul (by omega),?_⟩
  intro m hm n
  rw [←mul_assoc,←Nat.cast_mul,
    squareTail_four_digit (m*a) n ((Nat.mul_le_mul_right a hm).trans_lt hsize)]
  have old : squareBit (n/4)=0 ∨ squareBit (n/4)=1 := by
    have := marker_le_one (n/4); omega
  rcases old with h|h
  · simp [h]
    exact_mod_cast (Nat.ne_of_lt hd)
  · have hc := check ⟨m,by omega⟩ ⟨3-n%4,by omega⟩
    rw [h,Nat.mul_one]
    exact_mod_cast hc

private theorem lower_of_check (a d M : ℕ) (ha : 0<a) (hd : 0<d)
    (hsize : M*a<9999)
    (check : ∀ m : Fin (M+1), ∀ j : Fin 4, ((m.val*a)/10^j.val)%10 ≠ d) :
    ¬UniformBlockBound 10 1 (d:ℤ) M := by
  obtain ⟨x,_,hi,avoid⟩ := exists_squareTail_digit_witness a d M ha hd hsize check
  intro all
  obtain ⟨m,_,hm,hit⟩ := all x hi
  obtain ⟨n,_,hn⟩ := hit 0
  exact avoid m hm n hn

theorem not_uniformBlockBound_four : ¬UniformBlockBound 10 1 4 31 :=
  lower_of_check 125 4 31 (by decide) (by decide) (by decide) (by decide)

theorem not_uniformBlockBound_six : ¬UniformBlockBound 10 1 6 23 :=
  lower_of_check 25 6 23 (by decide) (by decide) (by decide) (by decide)

theorem not_uniformBlockBound_eight : ¬UniformBlockBound 10 1 8 31 :=
  lower_of_check 25 8 31 (by decide) (by decide) (by decide) (by decide)

theorem not_uniformBlockBound_nine : ¬UniformBlockBound 10 1 9 71 :=
  lower_of_check 125 9 71 (by decide) (by decide) (by decide) (by decide)

end
end DecimalBlocks
