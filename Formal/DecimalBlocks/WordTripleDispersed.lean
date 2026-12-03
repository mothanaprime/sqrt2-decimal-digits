import DecimalBlocks.WordTripleSharedNorm
import Mathlib.Data.Nat.Choose.Cast

namespace DecimalBlocks.WordTripleDispersed

open WordLibrarySums

/-- Perturbing a real number by less than its distance to every integer keeps its floor. -/
theorem stable_floor {a y e : ℝ} (near : |a-y| ≤ e)
    (margin : ∀ z : ℤ, e < |y-z|) : ⌊a⌋ = ⌊y⌋ := by
  have lo := margin ⌊y⌋
  rw [abs_of_nonneg (sub_nonneg.mpr (Int.floor_le y))] at lo
  have hi := margin (⌊y⌋+1)
  push_cast at hi
  rw [abs_of_nonpos (sub_nonpos.mpr (Int.lt_floor_add_one y).le)] at hi
  rw [abs_le] at near
  exact Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩

/-- The carry depends only on the fractional parts of the target and early summand. -/
theorem early_carry {A B Y e : ℝ} (hit : |A+B-Y| ≤ e)
    (margin : ∀ z : ℤ, e < |Y-B-z|) :
    ⌊A⌋+⌊B⌋=if Int.fract B ≤ Int.fract Y then ⌊Y⌋ else ⌊Y⌋-1 := by
  have near : |A-(Y-B)| ≤ e := by convert hit using 2; ring
  rw [stable_floor near margin]
  have b0 := Int.fract_nonneg B
  have b1 := Int.fract_lt_one B
  have y0 := Int.fract_nonneg Y
  have y1 := Int.fract_lt_one Y
  simp only [Int.fract] at b0 b1 y0 y1 ⊢
  split_ifs with le
  · have eq : ⌊Y-B⌋ = ⌊Y⌋-⌊B⌋ := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨by linarith,by linarith⟩
    omega
  · have eq : ⌊Y-B⌋ = ⌊Y⌋-⌊B⌋-1 := by
      apply Int.floor_eq_iff.mpr
      push_cast
      exact ⟨by linarith,by linarith⟩
    omega

private theorem floor_residue (x : ℝ) (n j : ℕ) :
    cell x n j ≡ ⌊(10:ℝ)^(j+n)*x⌋ [ZMOD (10:ℤ)^n] := by
  rw [cell_eq_block, radixBlock, Int.modEq_iff_dvd]
  exact ⟨⌊(10:ℝ)^j*x⌋, by push_cast; ring⟩

/-- Each observed modular sum is explicitly recoverable from early data and
an interval for a late hit; the late fractional tail is absent from the label. -/
theorem actual_carry (x : ℝ) (n i I : ℕ) (Y e : ℝ)
    (hit : |(10:ℝ)^(I+n)*x + 10^(i+n)*x - Y| ≤ e)
    (margin : ∀ z : ℤ, e < |Y-(10:ℝ)^(i+n)*x-z|) :
    cell x n I+cell x n i ≡
      (if Int.fract ((10:ℝ)^(i+n)*x) ≤ Int.fract Y then ⌊Y⌋ else ⌊Y⌋-1)
      [ZMOD (10:ℤ)^n] := by
  have hf := early_carry hit margin
  have hr := (floor_residue x n I).add (floor_residue x n i)
  rwa [hf] at hr

/-- A grid target gives a single label to every row, irrespective of its late tail. -/
theorem grid_label (x : ℝ) (n i I : ℕ) (U : ℤ) (e : ℝ)
    (hit : |(10:ℝ)^(I+n)*x + 10^(i+n)*x - U| ≤ e)
    (lower : e < Int.fract ((10:ℝ)^(i+n)*x))
    (upper : Int.fract ((10:ℝ)^(i+n)*x) < 1-e) :
    cell x n I + cell x n i ≡ U-1 [ZMOD (10:ℤ)^n] := by
  let A := (10:ℝ)^(I+n)*x
  let B := (10:ℝ)^(i+n)*x
  change |A+B-U| ≤ e at hit
  change e < B-(⌊B⌋:ℝ) at lower
  change B-(⌊B⌋:ℝ) < 1-e at upper
  rw [abs_le] at hit
  have hf : ⌊A⌋ = U-⌊B⌋-1 := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith,by linarith⟩
  have sumEq : ⌊A⌋ + ⌊B⌋ = U-1 := by omega
  have hr := (floor_residue x n I).add (floor_residue x n i)
  change cell x n I + cell x n i ≡ ⌊A⌋ + ⌊B⌋ [ZMOD (10:ℤ)^n] at hr
  rwa [sumEq] at hr

/-- The sqrt(2) norm separates two distinct integral phase coefficients at resolution 4/D. -/
theorem phase_gap {q z : ℤ} (nonzero : q ≠ 0) {D : ℝ} (pos : 0 < D)
    (fit : 16*|(q:ℝ)| < D) : 4/D < |(q:ℝ)*Real.sqrt 2-z| := by
  have g := PrimeStrideMoments.sqrt_two_gap (-z) q nonzero
  rw [Int.cast_neg, neg_add_eq_sub, mul_comm (Real.sqrt 2) _] at g
  by_contra! le
  have small := mul_le_mul_of_nonneg_left le (show 0≤4*|(q:ℝ)| by positivity)
  have bnd := g.trans small
  rw [← mul_div_assoc, le_div_iff₀ pos] at bnd
  linarith

/-- At least r-2 of five or more rows survive a split into two exact carry labels. -/
theorem rich_two_labels (a b : ℕ) (enough : 5 ≤ a+b) :
    a+b-2 ≤ (if 3≤a then a else 0) + (if 3≤b then b else 0) := by
  split_ifs <;> omega

open Finset WordSumTriples WordSumCore WordSumPaths

/-- Distinct observed second summands certify that many representations in the full sets. -/
theorem witness_count {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S J : Finset G) (y : G) (covered : J ⊆ S) (realized : ∀ s ∈ J, y-s ∈ A) :
    J.card ≤ reps A S y := by
  unfold reps revNeighbours
  apply Finset.card_le_card_of_injOn (fun s => y-s)
  · intro s hs
    exact Finset.mem_filter.mpr ⟨realized s hs, by simpa [adjacent] using covered hs⟩
  · intro s _ s' _ eq
    exact sub_right_inj.mp eq

/-- Combine original targets and times after pooling on the observed residue.
Each short prefix word is counted once per residue, even with many seed witnesses. -/
theorem pooled_rich_mass {G : Type*} [AddCommGroup G] [DecidableEq G]
    (A S Y : Finset G) (J : G → Finset G) (covered : ∀ y ∈ Y, J y ⊆ S)
    (realized : ∀ y ∈ Y, ∀ s ∈ J y, y-s ∈ A) :
    ∑ y ∈ Y.filter (fun y => 3≤(J y).card), (J y).card ≤
      ∑ y ∈ Y.filter (fun y => 3≤reps A S y), reps A S y := by
  classical
  have cap y (hy : y ∈ Y) := witness_count A S (J y) y (covered y hy) (realized y hy)
  simp only [Finset.sum_filter]
  apply Finset.sum_le_sum
  intro y hy
  have h := cap y hy
  split_ifs <;> omega

/-- For a common endpoint V all signed difference words use three consecutive carries. -/
theorem three_gap_labels {A B V e : ℝ} (small : 2*e<1) (hit : |A-(B-V)|≤e) :
    let c := ⌊A⌋-⌊B⌋+⌊V⌋
    let low := ⌊-Int.fract V-e⌋
    low ≤ c ∧ c ≤ low+2 := by
  dsimp only
  let low := ⌊-Int.fract V-e⌋
  have b0 := Int.floor_le B
  have b1 := Int.lt_floor_add_one B
  have z0 := Int.floor_le (-Int.fract V-e)
  have z1 := Int.lt_floor_add_one (-Int.fract V-e)
  change (low:ℝ) ≤ -(V-⌊V⌋)-e at z0
  change -(V-⌊V⌋)-e < (low:ℝ)+1 at z1
  rw [abs_le] at hit
  have lo : ⌊B⌋-⌊V⌋+low ≤ ⌊A⌋ := by
    apply Int.le_floor.mpr; push_cast; linarith
  have hi : ⌊A⌋ < ⌊B⌋-⌊V⌋+low+3 := by
    apply Int.floor_lt.mpr; push_cast; linarith
  change low ≤ _ ∧ _ ≤ low+2
  omega

/-- Two difference words with the same carry give an equal sum after exchanging their early labels. -/
theorem cross_sum {G : Type*} [AddCommGroup G] {a b v L M : G}
    (same : L-a+v = M-b+v) : L+b = M+a := by
  linear_combination (norm := abel) same

/-- A set of k rows in three carry classes yields at least (k²-3k)/6 unordered matches. -/
theorem three_bucket_pairs (a b c : ℕ) :
    (a+b+c)^2 ≤ 6*(a.choose 2+b.choose 2+c.choose 2) + 3*(a+b+c) := by
  have r : ((a:ℝ)+b+c)^2 ≤ 6*((a.choose 2:ℝ)+b.choose 2+c.choose 2)+3*(a+b+c) := by
    simp only [Nat.cast_choose_two]
    nlinarith [sq_nonneg ((a:ℝ)-b),sq_nonneg ((a:ℝ)-c),sq_nonneg ((b:ℝ)-c)]
  exact_mod_cast r

private theorem place_step {a b : ℕ} (ab : a<b) :
    10*(10:ℤ)^a ≤ 10^b := by
  have h : (10:ℤ)^(a+1) ≤ 10^b := pow_le_pow_right₀ (by norm_num) ab
  simpa [pow_succ, mul_comm] using h

/-- A signed frequency with two positive digits below its negative digit uniquely determines
its endpoint and sorted positive pair. The competing positive digits need not be below theirs. -/
theorem recover_seed_frequency {t u v a b w : ℕ} (tu : t≤u) (uv : u<v) (ab : a≤b)
    (eq : (10:ℤ)^t+10^u-10^v=10^a+10^b-10^w) : t=a ∧ u=b ∧ v=w := by
  have ht := place_step (lt_of_le_of_lt tu uv)
  have hu := place_step uv
  have neg : (10:ℤ)^t+10^u-10^v < 0 := by linarith [show (0:ℤ)<10^v by positivity]
  have bw : b<w := by
    by_contra! h
    have le : (10:ℤ)^w≤10^b := pow_le_pow_right₀ (by norm_num) h
    linarith [show (0:ℤ)<10^a by positivity]
  have ha := place_step (lt_of_le_of_lt ab bw)
  have hb := place_step bw
  have vw : v=w := by
    rcases lt_trichotomy v w with h|h|h
    · have step := place_step h
      linarith [show (0:ℤ)<10^t by positivity, show (0:ℤ)<10^u by positivity]
    · exact h
    · have step := place_step h
      linarith [show (0:ℤ)<10^a by positivity, show (0:ℤ)<10^b by positivity]
  subst w
  have he : (10:ℤ)^t+10^u=10^a+10^b := by linarith
  have leftLe : (10:ℤ)^t≤10^u := pow_le_pow_right₀ (by norm_num) tu
  have rightLe : (10:ℤ)^a≤10^b := pow_le_pow_right₀ (by norm_num) ab
  have ub : u=b := by
    rcases lt_trichotomy u b with h|h|h
    · have step := place_step h
      linarith [show (0:ℤ)<10^a by positivity, show (0:ℤ)<10^u by positivity]
    · exact h
    · have step := place_step h
      linarith [show (0:ℤ)<10^t by positivity, show (0:ℤ)<10^b by positivity]
  subst b
  have powEq : (10:ℤ)^t=10^a := by linarith
  exact ⟨(pow_right_injective₀ (by norm_num : (0:ℤ)<10) (by norm_num : (10:ℤ)≠1)) powEq,rfl,rfl⟩

/-- Two signed frequencies close to the same arbitrary circle point coincide
once the quadratic separation estimate exceeds their combined errors. -/
theorem same_signature {f g u v : ℤ} {y e : ℝ}
    (line1 : |(f:ℝ)*Real.sqrt 2-y-u|≤e) (line2 : |(g:ℝ)*Real.sqrt 2-y-v|≤e)
    (fit : 8 * |((f-g:ℤ):ℝ)| * e < 1) : f=g := by
  have diff : |((f-g:ℤ):ℝ)*Real.sqrt 2-((u-v:ℤ):ℝ)|≤2*e := by
    push_cast
    rw [abs_le] at line1 line2 ⊢
    constructor <;> linarith
  by_contra ne
  have gap := PrimeStrideMoments.sqrt_two_gap (-(u-v)) (f-g) (sub_ne_zero.mpr ne)
  rw [Int.cast_neg, neg_add_eq_sub, mul_comm (Real.sqrt 2) _] at gap
  have z := gap.trans (mul_le_mul_of_nonneg_left diff (by positivity))
  linarith

private def residualDigit {m : ℕ} (c : Fin m → Fin m → ℤ) (j i : Fin m) : ℤ :=
  c j i - if i=j then 1 else 0

/-- With at most s negative target sites, a fixed unanchored left word can
complete at most s+1 different right indices. For one negative term the cap is two. -/
theorem completion_degree {m : ℕ} (rows : Finset (Fin m)) (c : Fin m → Fin m → ℤ)
    (s : ℕ) (unanchored : ∀ j ∈ rows, c j j ≤ 0)
    (negativeSites : ∀ j ∈ rows, ((univ : Finset (Fin m)).filter (fun i => c j i < 0)).card ≤ s)
    (bounded : ∀ j ∈ rows, ∀ k ∈ rows, ∀ i, |(c j i - (if i=j then 1 else 0)) -
      (c k i - (if i=k then 1 else 0))| ≤ 9)
    (same : ∀ j ∈ rows, ∀ k ∈ rows, (∑ i, (c j i - (if i=j then 1 else 0))*(10:ℤ)^i.val) =
      ∑ i, (c k i - (if i=k then 1 else 0))*(10:ℤ)^i.val) : rows.card ≤ s+1 := by
  classical
  by_cases empty : rows=∅
  · simp [empty]
  obtain ⟨k,hk⟩ := Finset.nonempty_iff_ne_empty.mpr empty
  let N := (univ : Finset (Fin m)).filter (fun i => c k i < 0)
  have sub : rows ⊆ insert k N := by
    intro j hj
    by_cases jk : j=k
    · simp [jk]
    · apply Finset.mem_insert_of_mem
      apply Finset.mem_filter.mpr
      refine ⟨mem_univ _,?_⟩
      let h (i : Fin m) := residualDigit c j i - residualDigit c k i
      have eq : ∑ i, h i*(10:ℤ)^i.val = 0 := by
        simp only [h, residualDigit, sub_mul, Finset.sum_sub_distrib] at *
        linarith [same j hj k hk]
      have val := WordLibrarySparseTransfer.balanced10_zero h (bounded j hj k hk) eq j
      simp [h,residualDigit,jk] at val
      linarith [unanchored j hj]
  exact (Finset.card_le_card sub).trans ((Finset.card_insert_le k N).trans
    (Nat.add_le_add_right (negativeSites k hk) 1))

/-- After at most two anchors per sum are removed, a uniform left degree cap
L bounds the total mass of all rich outputs by 3 L times the library size. -/
theorem rich_completion_cap {α β : Type*} [DecidableEq α] [DecidableEq β]
    (R : α → β → Prop) [DecidableRel R] (A : Finset α) (Y : Finset β) (r : β → ℕ) (L : ℕ)
    (left : ∀ a ∈ A, (neighbours R Y a).card ≤ L)
    (right : ∀ y ∈ Y, r y ≤ (revNeighbours R A y).card + 2) :
    ∑ y ∈ Y.filter (fun y => 3≤r y), r y ≤ 3*(A.card*L) := by
  classical
  have total : edgeCount R A Y ≤ A.card*L := by
    calc
      _ ≤ ∑ _a ∈ A, L := Finset.sum_le_sum left
      _ = _ := by simp
  rw [edgeCount_columns] at total
  rw [Finset.sum_filter]
  calc
    _ ≤ ∑ y ∈ Y, 3*(revNeighbours R A y).card := by
      apply Finset.sum_le_sum
      intro y hy
      have h := right y hy
      split_ifs <;> omega
    _ ≤ _ := by rw [← Finset.mul_sum]; exact Nat.mul_le_mul_left 3 total

end DecimalBlocks.WordTripleDispersed
