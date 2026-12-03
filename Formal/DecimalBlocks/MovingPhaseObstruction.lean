import DecimalBlocks.PrimeStrideMoments
import DecimalBlocks.RealDigits
import DecimalBlocks.SignedReturnBudget
import Mathlib.Tactic

namespace DecimalBlocks.MovingPhaseObstruction

/-- Of the nine lifts (r+u)/9, lift 7 detects phases below the trap and
lift 6 detects phases above it, even with an independent error in each lift. -/
theorem trap_of_avoiding_lifts {u y₆ y₇ : ℝ} (hu : 0 ≤ u) (hu' : u ≤ 1)
    (h₆ : |y₆ - (6+u)/9| ≤ 1/1000) (h₇ : |y₇ - (7+u)/9| ≤ 1/1000)
    (ha₆ : y₆ < 7/10 ∨ 8/10 ≤ y₆) (ha₇ : y₇ < 7/10 ∨ 8/10 ≤ y₇) :
    19/100 ≤ u ∧ u ≤ 31/100 := by
  obtain ⟨hl₆,hh₆⟩ := abs_le.mp h₆
  obtain ⟨hl₇,hh₇⟩ := abs_le.mp h₇
  constructor
  · rcases ha₇ with h | h <;> linarith
  · rcases ha₆ with h | h <;> linarith

/-- Two successive normalized phases in the trap force digit 2. -/
theorem forced_digit {u t : ℝ} {k : ℤ}
    (hu : 19/100 ≤ u ∧ u ≤ 31/100) (ht : 19/100 ≤ t ∧ t ≤ 31/100)
    (hstep : t = 10*u - k) : k = 2 := by
  obtain ⟨hu₀,hu₁⟩ := hu
  obtain ⟨ht₀,ht₁⟩ := ht
  have hk₀ : (1:ℝ) < k := by linarith
  have hk₁ : (k:ℝ) < 3 := by linarith
  have h₀ : (1:ℤ) < k := by exact_mod_cast hk₀
  have h₁ : k < (3:ℤ) := by exact_mod_cast hk₁
  omega

/-- The deviation of the phase from the repeating decimal 0.222... grows
by exactly a factor ten at each consecutive trapped step. -/
theorem trapped_amplification (u : ℕ → ℝ) (m : ℕ)
    (htrap : ∀ i ≤ m, 19/100 ≤ u i ∧ u i ≤ 31/100)
    (hstep : ∀ i < m, ∃ k : ℤ, u (i+1) = 10*u i - k) :
    u m - 2/9 = 10^m * (u 0 - 2/9) := by
  induction m with
  | zero => norm_num
  | succ m ih =>
    obtain ⟨k,hk⟩ := hstep m (by omega)
    have hk₂ := forced_digit (htrap m (by omega)) (htrap (m+1) (by omega)) hk
    rw [hk₂] at hk
    norm_num at hk
    have hind := ih (fun i hi => htrap i (by omega)) (fun i hi => hstep i (by omega))
    rw [pow_succ]
    linear_combination hk + 10*hind

/-- Explicit quadratic separation after projecting and clearing both
denominators.  The integer j is the lift of nine times the displaced centre. -/
theorem projected_norm {u : ℝ} (a j q : ℤ) (hq : 0 < q)
    (h : u = 9*(Real.sqrt 2+(a:ℝ)/q) - j) :
    1 ≤ 2916*(q:ℝ)^2 * |u-2/9| := by
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have sep := DecimalBlocks.PrimeStrideMoments.sqrt_two_gap
    (81*a-9*q*j-2*q) (81*q) (by positivity)
  push_cast at sep
  have e : (81*(a:ℝ)-9*q*j-2*q) + Real.sqrt 2*(81*q) = 9*q*(u-2/9) := by
    rw [h]
    field_simp
    ring
  rw [e, abs_of_pos (show (0:ℝ) < 81*q by positivity),
    abs_mul, abs_of_pos (show (0:ℝ) < 9*q by positivity)] at sep
  calc
    (1:ℝ) ≤ 4*(81*q)*(9*q*|u-2/9|) := sep
    _ = 2916*(q:ℝ)^2 * |u-2/9| := by ring

/-- A full trapped orbit segment forces 10^m ≤ 255.96 q².  Taking the
first m with 10^m ≥ 256 q² is sufficient to contradict avoidance. -/
theorem trapped_length_bound (u : ℕ → ℝ) (m : ℕ) (a j q : ℤ) (hq : 0 < q)
    (hcentre : u 0 = 9*(Real.sqrt 2+(a:ℝ)/q) - j)
    (htrap : ∀ i ≤ m, 19/100 ≤ u i ∧ u i ≤ 31/100)
    (hstep : ∀ i < m, ∃ k : ℤ, u (i+1) = 10*u i - k) :
    (10:ℝ)^m ≤ (6399/25)*(q:ℝ)^2 := by
  have hnorm := projected_norm a j q hq hcentre
  have hamp := congrArg abs (trapped_amplification u m htrap hstep)
  rw [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ 10^m by positivity)] at hamp
  obtain ⟨hm₀,hm₁⟩ := htrap m (by omega)
  have last : |u m-2/9| ≤ 79/900 := abs_le.mpr ⟨by linarith, by linarith⟩
  calc
    (10:ℝ)^m = (10:ℝ)^m * 1 := by ring
    _ ≤ 10^m * (2916*(q:ℝ)^2 * |u 0-2/9|) :=
      mul_le_mul_of_nonneg_left hnorm (by positivity)
    _ = 2916*(q:ℝ)^2 * ((10:ℝ)^m * |u 0-2/9|) := by ring
    _ = 2916*(q:ℝ)^2 * |u m-2/9| := by rw [← hamp]
    _ ≤ 2916*(q:ℝ)^2 * (79/900) := mul_le_mul_of_nonneg_left last (by positivity)
    _ = (6399/25)*(q:ℝ)^2 := by ring

private theorem choose_lift (i : ℕ) (j r : ℤ) :
    ∃ s : ℤ, 0 ≤ s ∧ s < 9 ∧ ∃ k : ℤ, j + (10:ℤ)^i*s = 9*k+r := by
  let s := (r-j)%9
  let d := (r-j)/9
  have hsd : j+s = r-9*d := by dsimp [s,d]; omega
  have hb : (10:ℤ) ≡ 1 [ZMOD 9] := by decide
  have hi : (10:ℤ)^i ≡ 1 [ZMOD 9] := by simpa using hb.pow i
  obtain ⟨v,hv⟩ := Int.modEq_iff_dvd.mp hi.symm
  have hp : (10:ℤ)^i = 1+9*v := by omega
  refine ⟨s, Int.emod_nonneg _ (by decide), Int.emod_lt_of_pos _ (by decide), v*s-d, ?_⟩
  rw [hp]
  linear_combination hsd

/-- A finite nine-row packet about sqrt(2)+a/q must exhibit a decimal 7.
The integers in the approximation hypothesis allow arbitrary circle lifts. -/
theorem packet_hits_seven (row : ℤ → ℝ) (m : ℕ) (a q : ℤ) (hq : 0 < q)
    (hheight : 256*(q:ℝ)^2 ≤ (10:ℝ)^m)
    (hrows : ∀ s : ℤ, 0 ≤ s → s < 9 → ∃ l : ℤ,
      |row s - (Real.sqrt 2+(a:ℝ)/q+(s:ℝ)/9) - l| * 10^m ≤ 1/1000) :
    ∃ s : ℤ, 0 ≤ s ∧ s < 9 ∧ ∃ i ≤ m, ∃ h : ℤ,
      (h:ℝ) + 7/10 ≤ 10^i * row s ∧ 10^i * row s < (h:ℝ) + 8/10 := by
  by_contra hn
  let y := Real.sqrt 2+(a:ℝ)/q
  let j (i : ℕ) : ℤ := ⌊9*(10:ℝ)^i*y⌋
  let u (i : ℕ) : ℝ := Int.fract (9*(10:ℝ)^i*y)
  have hu (i : ℕ) : u i = 9*(10:ℝ)^i*y - (j i:ℝ) := rfl
  have havoid (i : ℕ) (hi : i ≤ m) (r : ℤ) : ∃ v : ℝ,
      |v-((r:ℝ)+u i)/9| ≤ 1/1000 ∧ (v < 7/10 ∨ 8/10 ≤ v) := by
    obtain ⟨s,hs,hs',k,hk⟩ := choose_lift i (j i) r
    obtain ⟨l,hl⟩ := hrows s hs hs'
    let h := k+(10:ℤ)^i*l
    refine ⟨(10:ℝ)^i*row s - h, ?_, ?_⟩
    · have hc : (j i:ℝ)+(10:ℝ)^i*(s:ℝ) = 9*(k:ℝ)+r := by exact_mod_cast hk
      have he : (10:ℝ)^i*row s - h - ((r:ℝ)+u i)/9 =
          (10:ℝ)^i * (row s-(y+(s:ℝ)/9)-l) := by
        rw [hu]
        dsimp [h]
        push_cast
        linear_combination hc / 9
      have hpow : (10:ℝ)^i ≤ 10^m := by gcongr; norm_num
      rw [he, abs_mul, abs_of_pos (show (0:ℝ) < 10^i by positivity), mul_comm]
      exact (mul_le_mul_of_nonneg_left hpow (abs_nonneg _)).trans hl
    · by_contra! hx
      exact hn ⟨s,hs,hs',i,hi,h,by linarith [hx.1],by linarith [hx.2]⟩
  have htrap (i : ℕ) (hi : i ≤ m) : 19/100 ≤ u i ∧ u i ≤ 31/100 := by
    obtain ⟨v,hv,hv'⟩ := havoid i hi 6
    obtain ⟨w,hw,hw'⟩ := havoid i hi 7
    exact trap_of_avoiding_lifts (Int.fract_nonneg _) (Int.fract_lt_one _).le hv hw hv' hw'
  have hstep (i : ℕ) (_ : i < m) : ∃ k : ℤ, u (i+1) = 10*u i-k := by
    refine ⟨j (i+1)-10*j i, ?_⟩
    rw [hu,hu,pow_succ]
    push_cast
    ring
  have h₀ : u 0 = 9*(Real.sqrt 2+(a:ℝ)/q) - j 0 := by simpa [y] using hu 0
  have upper := trapped_length_bound u m a (j 0) q hq h₀ htrap hstep
  have qp : 0 < (q:ℝ) := by exact_mod_cast hq
  nlinarith [sq_pos_of_pos qp]

/-- Rows chosen at actual late shifts of sqrt(2) give a true digit of the
original number. The denominator and the row indices may vary with N. -/
theorem late_packet_digit (N m : ℕ) (L : ℤ → ℕ) (a q : ℤ) (hq : 0 < q)
    (hheight : 256*(q:ℝ)^2 ≤ (10:ℝ)^m)
    (hlate : ∀ s : ℤ, 0 ≤ s → s < 9 → N ≤ L s)
    (hrows : ∀ s : ℤ, 0 ≤ s → s < 9 → ∃ l : ℤ,
      |(10:ℝ)^(L s)*√2 - (√2+(a:ℝ)/q+(s:ℝ)/9) - l| * 10^m ≤ 1/1000) :
    ∃ n ≥ N, radixBlock 10 n 1 (Real.sqrt 2) = 7 := by
  obtain ⟨s,hs,hs',i,_,h,hl,hh⟩ := packet_hits_seven
    (fun s => (10:ℝ)^(L s)*√2) m a q hq hheight hrows
  refine ⟨i+L s, by have := hlate s hs hs'; omega, ?_⟩
  let z := (10:ℝ)^(i+L s)*√2
  have hz : z = (10:ℝ)^i*((10:ℝ)^(L s)*√2) := by dsimp [z]; rw [pow_add]; ring
  have hcell : (h:ℝ)+7/10 ≤ z ∧ z < (h:ℝ)+8/10 := ⟨hz ▸ hl, hz ▸ hh⟩
  have hfloor : ⌊z⌋ = h := Int.floor_eq_iff.mpr ⟨by linarith [hcell.1],by linarith [hcell.2]⟩
  rw [radixBlock_eq_floor_fract, pow_one]
  change ⌊(10:ℝ)*(z-⌊z⌋)⌋ = 7
  rw [hfloor, Int.floor_eq_iff]
  norm_num
  constructor <;> linarith [hcell.1,hcell.2]

/-- A single lift lies strictly inside the 7 cylinder with the indicated
margin. Which lift to use only depends on the projected phase u. -/
theorem one_lift_margin {u : ℝ} (h₀ : 0 ≤ u) (h₁ : u ≤ 1)
    (hgap : 1/12 < |u-2/9|) :
    ∃ r : ℤ, (r=6 ∨ r=7) ∧
      7/10+1/1620 < ((r:ℝ)+u)/9 ∧ ((r:ℝ)+u)/9 < 8/10-1/1620 := by
  rcases lt_abs.mp hgap with h | h
  · exact ⟨6, Or.inl rfl, by norm_num; linarith, by norm_num; linarith⟩
  · exact ⟨7, Or.inr rfl, by norm_num; linarith, by norm_num; linarith⟩

/-- The witness s is selected before the numerator a, so the same row works
for every one of the 10^j rational translates at this denominator. -/
theorem power_ten_row (j : ℕ)
    (hgap : ∀ t : ℤ, 1/12 < |(10:ℝ)^j*(9*√2-2/9)-t|) :
    ∃ s : ℤ, 0 ≤ s ∧ s < 9 ∧ ∀ (a l : ℤ) (row : ℝ),
      |row-(√2+(a:ℝ)/10^j+(s:ℝ)/9)-l| * 10^j ≤ 1/1620 →
      radixBlock 10 j 1 row = 7 := by
  let J : ℤ := ⌊9*(10:ℝ)^j*√2⌋
  let u := Int.fract (9*(10:ℝ)^j*√2)
  have hu : u = 9*(10:ℝ)^j*√2-(J:ℝ) := rfl
  have hb : (10:ℤ) ≡ 1 [ZMOD 9] := by decide
  have hi : (10:ℤ)^j ≡ 1 [ZMOD 9] := by simpa using hb.pow j
  obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp hi.symm
  have hr : (10:ℝ)^j-1=9*(d:ℝ) := by exact_mod_cast hd
  have hg := hgap (J-2*d)
  have he : (10:ℝ)^j*(9*√2-2/9) - ((J-2*d:ℤ):ℝ) = u-2/9 := by
    rw [hu]
    push_cast
    linear_combination -2/9*hr
  rw [he] at hg
  obtain ⟨r,_,hr₀,hr₁⟩ := one_lift_margin (Int.fract_nonneg _) (Int.fract_lt_one _).le hg
  obtain ⟨s,hs,hs',k,hk⟩ := choose_lift j J r
  refine ⟨s,hs,hs',?_⟩
  intro a l row hrow
  let h := k+a+(10:ℤ)^j*l
  have kc : (J:ℝ)+(10:ℝ)^j*s=9*(k:ℝ)+r := by exact_mod_cast hk
  have hp : (10:ℝ)^j ≠ 0 := by positivity
  have hpos : (0:ℝ) < 10^j := by positivity
  have eqn : (10:ℝ)^j * row - h - ((r:ℝ)+u)/9 =
      (10:ℝ)^j * (row-(√2+(a:ℝ)/10^j+(s:ℝ)/9)-l) := by
    rw [hu]
    dsimp only [h]
    push_cast
    field_simp
    linear_combination 9*(10:ℝ)^j*kc
  have habs : |(10:ℝ)^j * row - h - ((r:ℝ)+u)/9| ≤ 1/1620 := by
    rw [eqn,abs_mul,abs_of_pos hpos,mul_comm]
    exact hrow
  obtain ⟨hl,hh⟩ := abs_le.mp habs
  have lower : (h:ℝ)+7/10 ≤ (10:ℝ)^j*row := by linarith
  have upper : (10:ℝ)^j*row < (h:ℝ)+8/10 := by linarith
  have hfloor : ⌊(10:ℝ)^j*row⌋ = h := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  rw [radixBlock_eq_floor_fract, pow_one]
  change ⌊(10:ℝ)*((10:ℝ)^j*row-⌊(10:ℝ)^j*row⌋)⌋ = 7
  rw [hfloor, Int.floor_eq_iff]
  norm_num
  constructor <;> linarith

theorem shifted_square :
    9*(9*√2-2/9)^2 + 4*(9*√2-2/9) = (1458:ℝ)-4/9 := by
  have hs : (√(2:ℝ))^2=2 := Real.sq_sqrt (by norm_num)
  linear_combination 729*hs

/-- An explicit cost bound for every balanced expansion close to
10^N(9 sqrt(2)−2/9). Negating the quadratic equation gives −1457−5/9. -/
theorem shifted_support_budget (N : ℕ) (A : Finset ℕ) (a : ℕ → ℤ) (p : ℕ → ℕ) (B : ℝ)
    (cap : ∀ i ∈ A, |(a i:ℝ)| ≤ B)
    (near : |10^N*(9*√2-2/9)-((∑ i∈A, a i*10^(p i):ℤ):ℝ)| ≤ 1) :
    4*(N:ℝ) ≤ (A.card:ℝ)^2*9*B^2 + A.card*4*B + 247 := by
  have h := DecimalBlocks.SignedReturnBudget.residue_budget
    (9*√2-2/9) (-9) (-4) (-1457) (by push_cast; linarith [shifted_square])
    N A a p B cap near
  have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hsp := Real.sqrt_nonneg (2:ℝ)
  have hy : |9*√2-2/9| ≤ (13:ℝ) := abs_le.mpr ⟨by nlinarith,by nlinarith⟩
  norm_num at h
  linarith

def goodScale (j : ℕ) : Prop :=
  ∀ t : ℤ, 1/12 < |(10:ℝ)^j*(9*√2-2/9)-t|

/-- Counts the actual radii exceeding 1/12 at the positions 0 through N. -/
noncomputable def goodScaleCount (N : ℕ) : ℕ := by
  classical
  exact ((Finset.range (N+1)).filter goodScale).card

private noncomputable def nearest (j : ℕ) : ℤ := round ((10:ℝ)^j*(9*√2-2/9))

private noncomputable def coeff : ℕ → ℤ
  | 0 => nearest 0
  | j+1 => nearest (j+1) - 10*nearest j

private theorem coeff_bound (j : ℕ) : |(coeff j : ℝ)| ≤ 14 := by
  have hr (k : ℕ) : |(10:ℝ)^k*(9*√2-2/9)-nearest k| ≤ 1/2 := abs_sub_round _
  cases j with
  | zero =>
    obtain ⟨hl,hh⟩ := abs_le.mp (hr 0)
    simp only [pow_zero,one_mul] at hl hh
    have hs := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
    have hp := Real.sqrt_nonneg (2:ℝ)
    apply abs_le.mpr
    dsimp only [coeff]
    constructor <;> nlinarith
  | succ j =>
    obtain ⟨hl,hh⟩ := abs_le.mp (hr j)
    obtain ⟨hl',hh'⟩ := abs_le.mp (hr (j+1))
    rw [pow_succ] at hl' hh'
    dsimp only [coeff]
    push_cast
    apply abs_le.mpr
    constructor <;> linarith

private theorem no_change {j : ℕ} (h₀ : ¬goodScale j) (h₁ : ¬goodScale (j+1)) :
    coeff (j+1) = 0 := by
  have close (k : ℕ) (h : ¬goodScale k) : |(10:ℝ)^k*(9*√2-2/9)-nearest k| ≤ 1/12 := by
    simp only [goodScale, not_forall, not_lt] at h
    obtain ⟨t,ht⟩ := h
    exact (round_le _ t).trans ht
  obtain ⟨hl,hh⟩ := abs_le.mp (close j h₀)
  obtain ⟨hl',hh'⟩ := abs_le.mp (close (j+1) h₁)
  rw [pow_succ] at hl' hh'
  have e₁ : (-1:ℝ) < (nearest (j+1):ℝ)-10*nearest j := by linarith
  have e₂ : (nearest (j+1):ℝ)-10*nearest j < 1 := by linarith
  have h₁' : (-1:ℤ) < nearest (j+1)-10*nearest j := by exact_mod_cast e₁
  have h₂' : nearest (j+1)-10*nearest j < 1 := by exact_mod_cast e₂
  dsimp only [coeff]
  omega

private theorem expansion (N : ℕ) :
    ∑ i ∈ Finset.range (N+1), coeff i*10^(N-i) = nearest N := by
  induction N with
  | zero => simp [coeff]
  | succ N ih =>
    rw [Finset.sum_range_succ]
    have hs : ∑ i ∈ Finset.range (N+1), coeff i*10^(N+1-i) =
        10*(∑ i ∈ Finset.range (N+1),coeff i*10^(N-i)) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [show N+1-i=(N-i)+1 by omega,pow_succ]
      ring
    rw [hs,ih]
    simp [coeff]

/-- The actual number of powers of ten admitting a common row for all
numerators satisfies an explicit square-root lower bound at every N. -/
theorem good_scale_lower (N : ℕ) :
    (Real.sqrt N-23)/46 ≤ (goodScaleCount N : ℝ) := by
  classical
  let S := (Finset.range (N+1)).filter goodScale
  let A := (Finset.range (N+1)).filter (fun i => coeff i ≠ 0)
  have sub : A ⊆ insert 0 (S ∪ S.image (fun i => i+1)) := by
    intro i hi
    obtain ⟨hr,hc⟩ := Finset.mem_filter.mp hi
    cases i with
    | zero => simp
    | succ j =>
      apply Finset.mem_insert_of_mem
      apply Finset.mem_union.mpr
      by_cases hj : goodScale j
      · right
        apply Finset.mem_image.mpr
        exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
          (by have := Finset.mem_range.mp hr; omega), hj⟩, rfl⟩
      · left
        apply Finset.mem_filter.mpr
        exact ⟨hr, by by_contra h; exact hc (no_change hj h)⟩
  have card : A.card ≤ 1+2*goodScaleCount N := by
    have h₀ := Finset.card_le_card sub
    have h₁ := Finset.card_insert_le 0 (S ∪ S.image (fun i => i+1))
    have h₂ := Finset.card_union_le S (S.image (fun i => i+1))
    have h₃ : (S.image (fun i => i+1)).card ≤ S.card := Finset.card_image_le
    change A.card ≤ 1+2*S.card
    omega
  have sumA : (∑ i ∈ A, coeff i*10^(N-i)) = nearest N := by
    rw [←expansion N]
    apply Finset.sum_subset (Finset.filter_subset ..)
    intro i hi hn
    have hz : coeff i = 0 := by
      by_contra h
      exact hn (Finset.mem_filter.mpr ⟨hi,h⟩)
    simp [hz]
  have h := shifted_support_budget N A coeff (fun i => N-i) 14 (fun i _ => coeff_bound i)
    (by rw [sumA]; exact (abs_sub_round _).trans (by norm_num))
  let U : ℝ := 1+2*(goodScaleCount N:ℝ)
  have hu : (A.card:ℝ) ≤ U := by dsimp [U]; exact_mod_cast card
  have hs := pow_le_pow_left₀ (by positivity : (0:ℝ) ≤ A.card) hu 2
  have h₁ : 1 ≤ U := by dsimp [U]; exact le_add_of_nonneg_right (by positivity)
  have h₂ : U ≤ U^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (by linarith : 0 ≤ U)]
  have h₃ : Real.sqrt N ≤ 23*U := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · linarith
    · nlinarith only [h,hu,hs,h₁,h₂]
  dsimp [U] at h₃
  linarith

end DecimalBlocks.MovingPhaseObstruction
