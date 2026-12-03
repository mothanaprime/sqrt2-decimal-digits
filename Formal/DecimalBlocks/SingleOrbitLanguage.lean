import DecimalBlocks.RecurrentWords
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.Subadditive
import Mathlib.Analysis.SpecialFunctions.Log.Basic

namespace DecimalBlocks.SingleOrbitLanguage

open Finset Filter
open scoped Topology

/-- Length-n words starting at or after position T in one digit stream. -/
noncomputable def tailWords (s : DigitStream) (T n : ℕ) : Finset (Fin n → Fin 10) := by
  classical
  exact univ.filter fun w => ∃ i ≥ T, wordAt s n i = w

private theorem tail_mem {s : DigitStream} {T n : ℕ} {w : Fin n → Fin 10} :
    w ∈ tailWords s T n ↔ ∃ i ≥ T, wordAt s n i = w := by
  classical
  simp [tailWords]

private theorem rec_mem {s : DigitStream} {n : ℕ} {w : Fin n → Fin 10} :
    w ∈ recurrentWords s n ↔ ∀ T, w ∈ tailWords s T n := by
  classical
  simp [tail_mem, recurrentWords, recurrentValues]

theorem prefix_cost (s : DigitStream) (T n : ℕ) :
    (tailWords s 0 n).card ≤ T + (tailWords s T n).card := by
  classical
  let A := (range T).image (wordAt s n)
  have sub : tailWords s 0 n ⊆ A ∪ tailWords s T n := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := tail_mem.mp hw
    by_cases h : i < T
    · exact mem_union.mpr (.inl (mem_image.mpr ⟨i,mem_range.mpr h,rfl⟩))
    · exact mem_union.mpr (.inr (tail_mem.mpr ⟨i,by omega,rfl⟩))
  have h := (card_le_card sub).trans (card_union_le A (tailWords s T n))
  have hA : A.card ≤ T := by simpa [A] using (card_image_le (s:=range T) (f:=wordAt s n))
  omega

/-- The superlinear complexity estimate supplied by the subspace theorem for
algebraic irrationals survives deletion of any fixed prefix. -/
theorem superlinear_tail (s : DigitStream) (T : ℕ)
    (growth : ∀ C : ℕ, ∃ N, ∀ n≥N, C*n ≤ (tailWords s 0 n).card) :
    ∀ C : ℕ, ∃ N, ∀ n≥N, C*n ≤ (tailWords s T n).card := by
  intro C
  obtain ⟨N,hN⟩ := growth (C+1)
  refine ⟨max N T, fun n hn => ?_⟩
  have h := (hN n (le_trans (le_max_left ..) hn)).trans (prefix_cost s T n)
  rw [Nat.succ_mul] at h
  have t := le_trans (le_max_right N T) hn
  omega

private theorem split_bound (s : DigitStream) (T a b : ℕ) :
    (tailWords s T (a+b)).card ≤ (tailWords s T a).card*(tailWords s T b).card := by
  classical
  let A := tailWords s T a ×ˢ tailWords s T b
  let join (p : (Fin a → Fin 10) × (Fin b → Fin 10)) := Fin.append p.1 p.2
  have sub : tailWords s T (a+b) ⊆ A.image join := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := tail_mem.mp hw
    refine mem_image.mpr ⟨(wordAt s a i,wordAt s b (i+a)),mem_product.mpr
      ⟨tail_mem.mpr ⟨i,hi,rfl⟩,tail_mem.mpr ⟨i+a,by omega,rfl⟩⟩,?_⟩
    funext j
    refine Fin.addCases (fun v => ?_) (fun v => ?_) j
    · simp [join,wordAt,Fin.append_left]
    · simp [join,wordAt,Fin.append_right,Nat.add_assoc]
  simpa [A] using (card_le_card sub).trans card_image_le

private theorem all_bound (s : DigitStream) (T n : ℕ) : (tailWords s T n).card ≤ 10^n := by
  simpa [Fintype.card_fun] using (card_le_univ (tailWords s T n))

private theorem blocks (s : DigitStream) (T k m : ℕ) :
    (tailWords s T (m*k)).card ≤ (tailWords s T k).card^m := by
  induction m with
  | zero =>
    rw [Nat.zero_mul,pow_zero]
    exact (all_bound s T 0).trans_eq (pow_zero 10)
  | succ m ih =>
    rw [Nat.succ_mul,pow_succ]
    exact (split_bound s T (m*k) k).trans (Nat.mul_le_mul_right _ ih)

/-- At each fixed word length, all later factors are recurrent. The
cutoff can grow arbitrarily quickly with the word length. -/
private theorem stabilize (s : DigitStream) (k : ℕ) :
    ∃ T, tailWords s T k = recurrentWords s k := by
  classical
  have cutoff (w : Fin k → Fin 10) : ∃ T, w ∈ tailWords s T k → w ∈ recurrentWords s k := by
    by_cases h : w ∈ recurrentWords s k
    · exact ⟨0,fun _ => h⟩
    · have miss := mt rec_mem.mpr h
      push_neg at miss
      obtain ⟨T,hT⟩ := miss
      exact ⟨T,fun hw => False.elim (hT hw)⟩
  choose C cut using cutoff
  let T := univ.sup C
  refine ⟨T,?_⟩
  ext w
  exact ⟨fun h => by
    obtain ⟨i,hi,he⟩ := tail_mem.mp h
    exact cut w (tail_mem.mpr ⟨i,(le_sup (f:=C) (mem_univ w)).trans hi,he⟩),
    fun h => rec_mem.mp h T⟩

/-- Blocking at length k bounds both the recurrent language and the full
language in terms of recurrent k-factors of this very same sequence. -/
theorem recurrent_block_bounds (s : DigitStream) (k : ℕ) :
    ∃ T : ℕ, ∀ n : ℕ, let B := (recurrentWords s k).card^(n/k)*10^(n%k)
      (recurrentWords s n).card ≤ B ∧ (tailWords s 0 n).card ≤ T+B := by
  classical
  obtain ⟨T,stable⟩ := stabilize s k
  refine ⟨T,fun n => ?_⟩
  let B := (recurrentWords s k).card^(n/k)*10^(n%k)
  have cap : (tailWords s T n).card ≤ B := by
    have eq := Nat.mod_add_div n k
    have h := split_bound s T ((n/k)*k) (n%k)
    rw [show n/k*k+n%k=n by simpa [Nat.add_comm,Nat.mul_comm] using eq] at h
    have hb := blocks s T k (n/k)
    rw [stable] at hb
    exact h.trans (Nat.mul_le_mul hb (all_bound s T (n%k)))
  have sub : recurrentWords s n ⊆ tailWords s T n := fun _ h => rec_mem.mp h T
  exact ⟨(card_le_card sub).trans cap,(prefix_cost s T n).trans (Nat.add_le_add_left cap _)⟩

/-- One missing recurrent word gives the same exponential loss in the
recurrent language and, up to a constant T, in the full language. -/
theorem missing_word_bounds (s : DigitStream) {k : ℕ} (w : Fin k → Fin 10)
    (missing : w ∉ recurrentWords s k) :
    ∃ T : ℕ, ∀ n : ℕ, let B := (10^k-1)^(n/k)*10^(n%k)
      (recurrentWords s n).card ≤ B ∧ (tailWords s 0 n).card ≤ T+B := by
  classical
  have small : (recurrentWords s k).card ≤ 10^k-1 := by
    have h := card_lt_card (ssubset_univ_iff.mpr (show recurrentWords s k ≠ univ by
      intro eq; exact missing (eq ▸ mem_univ w)))
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at h
    omega
  obtain ⟨T,bound⟩ := recurrent_block_bounds s k
  refine ⟨T,fun n => ?_⟩
  have le := Nat.mul_le_mul_right (10^(n%k)) (Nat.pow_le_pow_left small (n/k))
  exact ⟨(bound n).1.trans le,(bound n).2.trans (Nat.add_le_add_left le _)⟩

/-- Missing a positive-length word eventually makes the proportion of
all n-digit words that ever occur tend to zero. -/
theorem missing_word_density (s : DigitStream) {k : ℕ} (hk : 0<k)
    (w : Fin k → Fin 10) (missing : w ∉ recurrentWords s k) :
    Tendsto (fun n : ℕ => ((tailWords s 0 n).card:ℝ)/10^n) atTop (𝓝 0) := by
  obtain ⟨T,bound⟩ := missing_word_bounds s w missing
  let Q := (10:ℝ)^k
  have hQ : 0<Q := by dsimp [Q]; positivity
  have big : 1≤Q := one_le_pow₀ (by norm_num)
  have lo : 0≤(Q-1)/Q := div_nonneg (by linarith) hQ.le
  have hi : (Q-1)/Q<1 := (div_lt_one hQ).mpr (by linarith)
  have cast : ((10^k-1:ℕ):ℝ) = Q-1 := by
    rw [Nat.cast_sub (Nat.one_le_pow _ _ (by decide))]
    simp [Q]
  have first : Tendsto (fun n : ℕ => (T:ℝ)/(10:ℝ)^n) atTop (𝓝 0) := by
    convert (tendsto_inv_atTop_zero.comp (tendsto_pow_atTop_atTop_of_one_lt
      (by norm_num : (1:ℝ)<10))).const_mul (T:ℝ) using 1
    simp [div_eq_mul_inv]
  have second := (tendsto_pow_atTop_nhds_zero_of_lt_one lo hi).comp
    (Nat.tendsto_div_const_atTop hk.ne')
  apply squeeze_zero (fun _ => by positivity)
    (g:=fun n : ℕ => (T:ℝ)/10^n+((Q-1)/Q)^(n/k))
  · intro n
    have num : ((tailWords s 0 n).card:ℝ) ≤ (T:ℝ)+(Q-1)^(n/k)*10^(n%k) := by
      rw [←cast]
      exact_mod_cast (bound n).2
    have den : (10:ℝ)^n=Q^(n/k)*10^(n%k) := by
      rw [←pow_mul,←pow_add,Nat.div_add_mod]
    apply (div_le_div_of_nonneg_right num (by positivity)).trans_eq
    rw [add_div,div_pow]
    congr 1
    rw [den]
    exact mul_div_mul_right _ _ (by positivity)
  · simpa using first.add second

/-- For the fractional part of any single real, all decimal words recur
if and only if the proportion of distinct words fails to tend to zero. -/
theorem disjunctive_iff_density (x : ℝ) :
    let s := realDigitStream (Int.fract x)
    (∀ k : ℕ, 0<k → ∀ w, w ∈ recurrentWords s k) ↔
      ¬ Tendsto (fun n : ℕ => ((tailWords s 0 n).card:ℝ)/10^n) atTop (𝓝 0) := by
  classical
  let s := realDigitStream (Int.fract x)
  change (∀ k : ℕ, 0<k → ∀ w, w ∈ recurrentWords s k) ↔ _
  constructor
  · intro full zero
    have eq (n : ℕ) (hn : 0<n) : tailWords s 0 n = univ := by
      ext w
      simp only [mem_univ,iff_true]
      exact rec_mem.mp (full n hn w) 0
    have one : Tendsto (fun n : ℕ => ((tailWords s 0 n).card:ℝ)/10^n) atTop (𝓝 1) := by
      apply tendsto_const_nhds.congr'
      filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
      simp [eq n hn,Fintype.card_fun]
    exact zero_ne_one (tendsto_nhds_unique zero one)
  · intro nonzero k hk w
    by_contra h
    exact nonzero (missing_word_density s hk w h)

/-- The exponential growth rate always exists, by Fekete's lemma. -/
theorem entropy_exists (s : DigitStream) (T : ℕ) :
    ∃ h : ℝ, Tendsto (fun n : ℕ => Real.log (tailWords s T n).card / n) atTop (𝓝 h) := by
  have pos (n : ℕ) : 0<(tailWords s T n).card :=
    card_pos.mpr ⟨_,tail_mem.mpr ⟨T,le_rfl,rfl⟩⟩
  have sub : Subadditive (fun n : ℕ => Real.log (tailWords s T n).card) := by
    intro i j
    have h := Real.log_le_log (by exact_mod_cast pos (i+j))
      (show ((tailWords s T (i+j)).card:ℝ) ≤
        ((tailWords s T i).card:ℝ)*(tailWords s T j).card by exact_mod_cast split_bound s T i j)
    rw [Real.log_mul (by exact_mod_cast (pos i).ne') (by exact_mod_cast (pos j).ne')] at h
    exact h
  refine ⟨sub.lim,sub.tendsto_lim ⟨0,?_⟩⟩
  rintro _ ⟨n,rfl⟩
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast pos n)) (Nat.cast_nonneg _)

/-- Each recurrent k-language bounds the rate of growth of the full
factor language of this orbit. Here h is the limit of n⁻¹ log p(n). -/
theorem entropy_le_recurrent (s : DigitStream) (k : ℕ) (hk : 0<k) {h : ℝ}
    (ent : Tendsto (fun n : ℕ => Real.log (tailWords s 0 n).card / n) atTop (𝓝 h)) :
    k*h ≤ Real.log (recurrentWords s k).card := by
  classical
  let A := (recurrentWords s k).card
  obtain ⟨U,stable⟩ := stabilize s k
  have apos : 0<A := by
    dsimp [A]
    rw [←stable]
    exact card_pos.mpr ⟨_,tail_mem.mpr ⟨U,le_rfl,rfl⟩⟩
  have ar : 0<(A:ℝ) := by exact_mod_cast apos
  obtain ⟨T,bound⟩ := recurrent_block_bounds s k
  have go : Tendsto (fun m : ℕ => m*k) atTop atTop :=
    tendsto_atTop_mono (fun m => Nat.le_mul_of_pos_right m hk) tendsto_id
  have left := (ent.comp go).const_mul (k:ℝ)
  have right : Tendsto (fun m : ℕ => Real.log (T+1:ℕ)/m+Real.log A) atTop
      (𝓝 (Real.log A)) := by
    simpa using (tendsto_const_div_atTop_nhds_zero_nat (Real.log (T+1:ℕ))).add_const (Real.log A)
  apply le_of_tendsto_of_tendsto left right
  filter_upwards [eventually_gt_atTop (0:ℕ)] with m hm
  have z := (bound (m*k)).2
  have cap : (tailWords s 0 (m*k)).card ≤ T + A^m := by
    simpa [A,Nat.mul_div_cancel _ hk] using z
  have posP : 0<(tailWords s 0 (m*k)).card :=
    card_pos.mpr ⟨_,tail_mem.mpr ⟨0,le_rfl,rfl⟩⟩
  have natcap : (tailWords s 0 (m*k)).card ≤ (T+1)*A^m := by
    have g := Nat.mul_le_mul_left T (Nat.one_le_pow m A apos)
    rw [Nat.add_mul,Nat.one_mul]
    exact cap.trans (Nat.add_le_add_right (by simpa using g) (A^m))
  have re : ((tailWords s 0 (m*k)).card:ℝ) ≤ ((T+1:ℕ):ℝ)*(A:ℝ)^m := by exact_mod_cast natcap
  have l := Real.log_le_log (by exact_mod_cast posP) re
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow] at l
  have mr : 0<(m:ℝ) := by exact_mod_cast hm
  have kr : 0<(k:ℝ) := by exact_mod_cast hk
  change (k:ℝ)*(Real.log (tailWords s 0 (m*k)).card / (m*k:ℕ)) ≤ _
  rw [Nat.cast_mul]
  calc
    (k:ℝ)*(Real.log (tailWords s 0 (m*k)).card / ((m:ℝ)*k))
        = Real.log (tailWords s 0 (m*k)).card / m := by field_simp; ring
    _ ≤ (Real.log (T+1:ℕ)+(m:ℝ)*Real.log A)/m := div_le_div_of_nonneg_right l mr.le
    _ = _ := by field_simp; ring

/-- Maximal entropy of a single decimal expansion is equivalent to
recurrence of every word. This imposes no frequency requirement. -/
theorem disjunctive_iff_max_entropy (x : ℝ) :
    let s := realDigitStream (Int.fract x)
    (∀ k : ℕ, 0<k → ∀ w, w ∈ recurrentWords s k) ↔
      Tendsto (fun n : ℕ => Real.log (tailWords s 0 n).card / n) atTop (𝓝 (Real.log 10)) := by
  classical
  let s := realDigitStream (Int.fract x)
  change (∀ k : ℕ, 0<k → ∀ w, w ∈ recurrentWords s k) ↔ _
  constructor
  · intro full
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_gt_atTop (0:ℕ)] with n hn
    have all : tailWords s 0 n=univ := by
      ext w; simp only [mem_univ,iff_true]; exact rec_mem.mp (full n hn w) 0
    change Real.log 10 = Real.log (tailWords s 0 n).card / n
    simp [all,Fintype.card_fun,Real.log_pow,hn.ne']
  · intro ent k hk w
    by_contra miss
    have strict := card_lt_card (ssubset_univ_iff.mpr (show recurrentWords s k ≠ univ by
      intro eq; exact miss (eq ▸ mem_univ w)))
    simp only [card_univ,Fintype.card_fun,Fintype.card_fin] at strict
    obtain ⟨T,eq⟩ := stabilize s k
    have pos : 0<(recurrentWords s k).card := by
      rw [←eq]; exact card_pos.mpr ⟨_,tail_mem.mpr ⟨T,le_rfl,rfl⟩⟩
    have loss : Real.log (recurrentWords s k).card < Real.log ((10:ℝ)^k) :=
      Real.log_lt_log (by exact_mod_cast pos) (by exact_mod_cast strict)
    rw [Real.log_pow] at loss
    exact (not_lt_of_ge (entropy_le_recurrent s k hk ent)) loss

end DecimalBlocks.SingleOrbitLanguage
