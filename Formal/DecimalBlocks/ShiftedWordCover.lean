import Mathlib.Tactic

namespace DecimalBlocks.ShiftedWordCover

/-- Two periodic centers on opposite sides of the midpoint, with strictly
overlapping maximal symmetric intervals inside the word cylinder. -/
theorem left_centers (B w : ℝ) (base : 10 ≤ B) (inside : 1 ≤ w)
    (left : 2*w < B-1) :
    let a := w/B
    let b := (w+1)/B
    let m := (w+1/2)/B
    let t := w/(B-1)
    let v := (10*w+5)/(10*B-1)
    a<t ∧ t<m ∧ m<v ∧ v<b ∧ v-m<t-a ∧ 2*v-b<2*t-a := by
  dsimp only
  have posB : 0 < B := by linarith
  have posT : 0 < B-1 := by linarith
  have posV : 0 < 10*B-1 := by linarith
  have ta : w/(B-1)-w/B = w/(B*(B-1)) := by
    field_simp [posB.ne',posT.ne']; ring
  have vm : (10*w+5)/(10*B-1)-(w+1/2)/B = (w+1/2)/(B*(10*B-1)) := by
    field_simp [posB.ne',posV.ne']; ring
  have am : w/B < w/(B-1) := by
    have hpos : 0 < w/(B*(B-1)) := div_pos (by linarith) (mul_pos posB posT)
    linarith only [ta,hpos]
  have tm : w/(B-1) < (w+1/2)/B := by
    apply (div_lt_div_iff₀ posT posB).mpr
    linarith only [left]
  have mv : (w+1/2)/B < (10*w+5)/(10*B-1) := by
    have hpos : 0 < (w+1/2)/(B*(10*B-1)) :=
      div_pos (by linarith) (mul_pos posB posV)
    linarith only [vm,hpos]
  have gaps : (10*w+5)/(10*B-1)-(w+1/2)/B < w/(B-1)-w/B := by
    rw [ta,vm]
    apply (div_lt_div_iff₀ (mul_pos posB posV) (mul_pos posB posT)).mpr
    have hmul : B ≤ w*B := by nlinarith only [mul_nonneg (sub_nonneg.mpr inside) posB.le]
    have hnum : (w+1/2)*(B-1) < w*(10*B-1) := by nlinarith only [hmul,posB]
    nlinarith only [mul_lt_mul_of_pos_left hnum posB]
  have midpoint : 2*((w+1/2)/B) = w/B+(w+1)/B := by ring
  exact ⟨am,tm,mv,by linarith only [midpoint,gaps,tm],gaps,by linarith only [midpoint,gaps]⟩

/-- If the inner ends overlap, the two symmetric open balls recognize
every point of the open word cylinder, with no boundary convention needed. -/
theorem open_cover (a b t v x : ℝ) (overlap : 2*v-b < 2*t-a) :
    (a<x ∧ x<b) → |x-t|<t-a ∨ |x-v|<b-v := by
  rintro ⟨ax,xb⟩
  by_cases h : x < 2*t-a
  · exact Or.inl (abs_lt.mpr ⟨by linarith,by linarith⟩)
  · exact Or.inr (abs_lt.mpr ⟨by linarith,by linarith⟩)

/-- Including the soundness direction gives exact recognition as an OR. -/
theorem exact_open_cover (a b t v x : ℝ) (ltMid : 2*t ≤ a+b)
    (gtMid : a+b ≤ 2*v) (overlap : 2*v-b < 2*t-a) :
    (a<x ∧ x<b) ↔ |x-t|<t-a ∨ |x-v|<b-v := by
  refine ⟨open_cover a b t v x overlap, ?_⟩
  rintro (h | h)
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact ⟨by linarith,by linarith⟩
  · obtain ⟨h₁,h₂⟩ := abs_lt.mp h
    exact ⟨by linarith,by linarith⟩

/-- For integral `w` these translations are integers, hence the circle
periods divide the original word length and one more than that length. -/
theorem periodic_center_equations (B w : ℝ) (base : 10 ≤ B) :
    B*(w/(B-1)) = w/(B-1)+w ∧
    (10*B)*((10*w+5)/(10*B-1)) = (10*w+5)/(10*B-1)+(10*w+5) := by
  have ht : B-1 ≠ 0 := by linarith
  have hv : 10*B-1 ≠ 0 := by linarith
  constructor <;> field_simp [ht,hv] <;> ring

/-- Reflection converts the left-hand configurations into right-hand ones. -/
theorem reflect_ball (x c r : ℝ) : |(1-x)-(1-c)|<r ↔ |x-c|<r := by
  rw [show (1-x)-(1-c) = -(x-c) by ring,abs_neg]

/-- A window attains its full capacity when every time has at least `copies`
hits, each center contributes at most once, and exactly `copies * τ`
centers are available. Every individual center must then contribute once. -/
theorem saturated_window {ι : Type*} (centers : Finset ι) (copies τ n : ℕ)
    (hit : ι → ℕ → ℕ) (size : centers.card = copies * τ)
    (eachTime : ∀ t ∈ Finset.range τ, copies ≤ ∑ i ∈ centers, hit i (n+t))
    (cap : ∀ i ∈ centers, ∑ t ∈ Finset.range τ, hit i (n+t) ≤ 1) :
    ∀ i ∈ centers, ∑ t ∈ Finset.range τ, hit i (n+t) = 1 := by
  apply (Finset.sum_eq_sum_iff_of_le cap).mp
  apply le_antisymm (Finset.sum_le_sum cap)
  calc
    (∑ _i ∈ centers, 1) = ∑ _t ∈ Finset.range τ, copies := by simp [size,Nat.mul_comm]
    _ ≤ ∑ t ∈ Finset.range τ, ∑ i ∈ centers, hit i (n+t) := Finset.sum_le_sum eachTime
    _ = ∑ i ∈ centers, ∑ t ∈ Finset.range τ, hit i (n+t) := Finset.sum_comm

/-- Comparing the two endpoint expansions of a length `τ+1` sum gives
periodicity for every center once every `τ`-window is saturated.
Taking `copies=2` gives the equality case of the two-center lower bound. -/
theorem period_of_saturated_windows {ι : Type*} (centers : Finset ι) (copies τ : ℕ)
    (hit : ι → ℕ → ℕ) (size : centers.card = copies * τ)
    (eachTime : ∀ n, copies ≤ ∑ i ∈ centers, hit i n)
    (cap : ∀ n, ∀ i ∈ centers, ∑ t ∈ Finset.range τ, hit i (n+t) ≤ 1) :
    ∀ n, ∀ i ∈ centers, hit i (n+τ) = hit i n := by
  intro n i hi
  have sat (s : ℕ) : ∑ t ∈ Finset.range τ, hit i (s+t) = 1 :=
    saturated_window centers copies τ s hit size (fun t _ => eachTime (s+t)) (cap s) i hi
  have next : ∑ t ∈ Finset.range τ, hit i (n+(t+1)) = 1 := by
    simpa only [Nat.add_assoc, Nat.add_comm 1] using sat (n+1)
  have ends := (Finset.sum_range_succ (fun t => hit i (n+t)) τ).symm.trans
    (Finset.sum_range_succ' (fun t => hit i (n+t)) τ)
  simpa only [sat n,next,Nat.zero_add,Nat.add_zero,Nat.add_left_cancel_iff] using ends

/-- The positions `t` and `10t` of one periodic orbit straddle the
midpoint of the all-zero cylinder and its two endpoint balls overlap. -/
theorem endpoint_centers (B : ℝ) (base : 10 ≤ B) :
    let t := 5/(100*B-1)
    0<t ∧ t<1/(2*B) ∧ 1/(2*B)<10*t ∧ 10*t<1/B ∧ 10*t-1/(2*B)<t := by
  have hB : 0 < B := by linarith
  have twoB : 0 < 2*B := by positivity
  have den : 0 < 100*B-1 := by linarith
  dsimp only
  rw [← mul_div_assoc (10:ℝ) 5]
  refine ⟨div_pos (by norm_num) den, (div_lt_div_iff₀ den twoB).mpr (by linarith),
    (div_lt_div_iff₀ twoB den).mpr (by linarith),
    (div_lt_div_iff₀ den hB).mpr (by linarith), ?_⟩
  rw [sub_lt_comm, ← sub_div]
  exact (div_lt_div_iff₀ den twoB).mpr (by linarith)

end DecimalBlocks.ShiftedWordCover
