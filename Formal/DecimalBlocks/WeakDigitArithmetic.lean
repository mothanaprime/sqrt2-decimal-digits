import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic

namespace DecimalBlocks.WeakDigitArithmetic

open Finset

/-- A factor starting at a zero-based position. -/
def word {α : Type*} (x : ℕ → α) (i : ℕ) : ℕ → List α
  | 0 => []
  | n+1 => x i :: word x (i+1) n

private theorem take_word {α : Type*} (x : ℕ → α) {j k : ℕ} (h : j ≤ k)
    (i : ℕ) : (word x i k).take j = word x i j := by
  induction j generalizing k i with
  | zero => simp [word]
  | succ j ih =>
    cases k with
    | zero => omega
    | succ k => simp [word, ih (Nat.le_of_succ_le_succ h)]

private theorem plateau {f : ℕ → ℕ} {k : ℕ} (start : 0 < f 0)
    (mono : ∀ j, f j ≤ f (j+1)) (small : f k ≤ k) :
    ∃ j < k, f j = f (j+1) := by
  by_contra! h
  have grows : ∀ i ≤ k, i+1 ≤ f i := by
    intro i
    induction i with
    | zero => omega
    | succ i ih =>
      intro hi
      have := ih (by omega)
      have := mono i
      have := h i (by omega)
      omega
  have := grows k le_rfl
  omega

/-- A dictionary of at most k nonempty-length factors admits a prefix depth
at which every prefix in the dictionary has a unique one-symbol extension. -/
theorem deterministic_prefix {α : Type*} [DecidableEq α]
    (S : Finset (List α)) (k : ℕ) (nonempty : S.Nonempty) (small : S.card ≤ k) :
    ∃ j < k, ∀ u ∈ S, ∀ v ∈ S, u.take j = v.take j →
      u.take (j+1) = v.take (j+1) := by
  let P := fun j => S.image (List.take j)
  have truncate (j : ℕ) : (P (j+1)).image (List.take j) = P j := by
    simp [P, image_image, Function.comp_def, List.take_take]
  have mono (j : ℕ) : (P j).card ≤ (P (j+1)).card := by
    rw [← truncate j]
    exact card_image_le
  obtain ⟨j, hj, eq⟩ := plateau (f := fun i => (P i).card)
    (card_pos.mpr (nonempty.image _)) mono (card_image_le.trans small)
  refine ⟨j, hj, ?_⟩
  have inj := injOn_of_card_image_eq (s := P (j+1)) (f := List.take j)
    (by rw [truncate, eq])
  intro u hu v hv same
  apply inj (mem_image_of_mem _ hu) (mem_image_of_mem _ hv)
  simpa [List.take_take] using same

/-- In four aligned factorial-length chunks, if the local length-k dictionary
has size at most k, the two middle chunks agree pointwise. -/
theorem middle_blocks_equal {α : Type*} [DecidableEq α]
    (x : ℕ → α) {k : ℕ} (hk : 0 < k)
    (S : Finset (List α)) (small : S.card ≤ k)
    (allowed : ∀ i, i+k ≤ 4*k.factorial → word x i k ∈ S) :
    ∀ t < k.factorial, x (k.factorial + t) = x (2*k.factorial + t) := by
  let Q := k.factorial
  have kQ : k ≤ Q := Nat.le_of_dvd (Nat.factorial_pos _) (Nat.dvd_factorial hk le_rfl)
  have localWord (i : ℕ) (hi : i ≤ 3*Q) : word x i k ∈ S :=
    allowed i (by change i+k ≤ 4*Q; omega)
  obtain ⟨j, hj, uniq⟩ := deterministic_prefix S k ⟨_, localWord 0 (by omega)⟩ small
  let st := fun i => word x i j
  have step (i l : ℕ) (hi : i ≤ 3*Q) (hl : l ≤ 3*Q) (same : st i = st l) :
      x i = x l ∧ st (i+1) = st (l+1) := by
    have h := uniq _ (localWord i hi) _ (localWord l hl)
    simp only [take_word x (Nat.le_of_lt hj), take_word x (Nat.succ_le_of_lt hj)] at h
    exact List.cons.inj (h same)
  let P := S.image (List.take j)
  have inside (i : ℕ) (hi : i ≤ 3*Q) : st i ∈ P := by
    apply mem_image.mpr
    exact ⟨word x i k, localWord i hi, take_word x (Nat.le_of_lt hj) i⟩
  obtain ⟨a, ha, b, hb, ne, same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (k+1)) (t := P) (f := st)
    (by rw [card_range]; exact Nat.lt_succ_of_le (card_image_le.trans small))
    (fun i hi => inside i (by have := mem_range.mp hi; omega))
  have ha' := mem_range.mp ha
  have hb' := mem_range.mp hb
  have ordered : ∃ u v, u < v ∧ v ≤ k ∧ st u = st v := by
    rcases lt_or_gt_of_ne ne with h | h
    · exact ⟨a, b, h, by omega, same⟩
    · exact ⟨b, a, h, by omega, same.symm⟩
  obtain ⟨u, v, uv, vk, huv⟩ := ordered
  let p := v-u
  have pup : u+p=v := by dsimp [p]; omega
  have pp : 0<p := by dsimp [p]; omega
  have unitPeriod (i : ℕ) (hui : u ≤ i) (endpt : i+p ≤ 3*Q) :
      st i = st (i+p) := by
    obtain ⟨s, rfl⟩ := Nat.exists_eq_add_of_le hui
    induction s with
    | zero => simpa [pup] using huv
    | succ s ih =>
      have h := (step (u+s) (u+s+p) (by omega) (by omega)
        (ih (by omega) (by omega))).2
      convert h using 1
      congr 1
      omega
  have multiple (s i : ℕ) (hui : u ≤ i) (endpt : i+s*p ≤ 3*Q) :
      st i = st (i+s*p) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.succ_mul] at endpt ⊢
      simpa [Nat.add_assoc] using (ih (by omega)).trans
        (unitPeriod (i+s*p) (by omega) (by omega))
  have dvd : p ∣ Q := Nat.dvd_factorial pp (by dsimp [p]; omega)
  obtain ⟨s, hs⟩ := dvd
  have hs' : s*p = Q := by simpa [Nat.mul_comm] using hs.symm
  intro t ht
  change t < Q at ht
  have h := multiple s (Q+t) (by omega) (by rw [hs']; omega)
  rw [hs'] at h
  have out := (step (Q+t) (Q+t+Q) (by omega) (by omega) h).1
  change x (Q+t) = x (2*Q+t)
  convert out using 1
  congr 1
  omega

private theorem word_shift {α : Type*} (x : ℕ → α) (a i k : ℕ) :
    word (fun t => x (a+t)) i k = word x (a+i) k := by
  induction k generalizing i with
  | zero => rfl
  | succ k ih => simp [word, ih, Nat.add_assoc]

/-- Four-to-one incidence bound for changes between consecutive aligned chunks
of the actual digit stream. T may be the set of all starts outside S. -/
theorem count_changes {α : Type*} [DecidableEq α] (x : ℕ → α) {k : ℕ} (hk : 0<k)
    (m : ℕ) (S : Finset (List α)) (small : S.card ≤ k) (T : Finset ℕ)
    (allowed : ∀ i, i+k ≤ m*k.factorial → i ∉ T → word x i k ∈ S) :
    ((range (m-1)).filter fun i =>
      word x (i*k.factorial) k.factorial ≠
      word x ((i+1)*k.factorial) k.factorial).card ≤ 2+4*T.card := by
  classical
  let Q := k.factorial
  have posQ : 0 < Q := Nat.factorial_pos _
  let charge : ℕ × ℕ → ℕ := fun z => z.1/Q-z.2+1
  let cover := (T ×ˢ range 4).image charge
  have covercard : cover.card ≤ T.card*4 := by
    apply card_image_le.trans
    simp
  have sub : ((range (m-1)).filter fun i =>
      word x (i*Q) Q ≠ word x ((i+1)*Q) Q) ⊆ insert 0 (insert (m-2) cover) := by
    intro i hi
    obtain ⟨bound, changed⟩ := mem_filter.mp hi
    have ib := mem_range.mp bound
    by_cases first : i=0
    · simp [first]
    by_cases last : i=m-2
    · simp [last]
    apply mem_insert_of_mem
    apply mem_insert_of_mem
    let h := i-1
    have hi' : h+1=i := by dsimp [h]; omega
    have hm : h+4 ≤ m := by dsimp [h]; omega
    have begin' : h*Q+Q=i*Q := by rw [← hi', Nat.add_mul]; simp
    have next' : h*Q+2*Q=(i+1)*Q := by rw [← hi']; ring
    have existsBad : ∃ z, z+k ≤ 4*Q ∧ h*Q+z ∈ T := by
      by_contra! allgood
      have eq := middle_blocks_equal (fun t => x (h*Q+t)) hk S small (by
        intro z hz
        rw [word_shift]
        apply allowed _ _ (allgood z hz)
        have mulbound := Nat.mul_le_mul_right Q hm
        rw [Nat.add_mul] at mulbound
        change z+k ≤ 4*Q at hz
        change h*Q+z+k ≤ m*Q
        omega)
      have point (t : ℕ) (ht : t<Q) : x (i*Q+t)=x ((i+1)*Q+t) := by
        have e := eq t ht
        change x (h*Q+(Q+t)) = x (h*Q+(2*Q+t)) at e
        simpa only [← Nat.add_assoc, begin', next'] using e
      have words (y z : ℕ) (n : ℕ) (agree : ∀ t<n, x (y+t)=x (z+t)) :
          word x y n = word x z n := by
        induction n generalizing y z with
        | zero => rfl
        | succ n ih =>
          simp only [word, List.cons.injEq]
          constructor
          · simpa using agree 0 (by omega)
          · apply ih
            intro t ht
            simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using agree (t+1) (by omega)
      exact changed (words _ _ _ point)
    obtain ⟨z, zbound, mem⟩ := existsBad
    have low : h ≤ (h*Q+z)/Q := (Nat.le_div_iff_mul_le posQ).mpr (by omega)
    have high : (h*Q+z)/Q < h+4 := (Nat.div_lt_iff_lt_mul posQ).mpr (by
      rw [Nat.add_mul]; omega)
    let r := (h*Q+z)/Q-h
    apply mem_image.mpr
    refine ⟨(h*Q+z,r), mem_product.mpr ⟨mem, mem_range.mpr (by dsimp [r]; omega)⟩, ?_⟩
    change (h*Q+z)/Q-r+1=i
    dsimp [r]
    omega
  have a := card_le_card sub
  have b := card_insert_le 0 (insert (m-2) cover)
  have c := card_insert_le (m-2) cover
  change _ ≤ 2+4*T.card
  change ((range (m-1)).filter fun i => word x (i*Q) Q ≠ word x ((i+1)*Q) Q).card ≤ _
  omega

/-- Two different companion digits inherit the respective lower bounds for two
distinct digits, uniformly over all prefix lengths in the chosen subsequence. -/
theorem two_companions (count : ℕ → Fin 10 → ℕ) (marked a b : Fin 10) (hab : a ≠ b) :
    ∃ s t : Fin 10, s ≠ marked ∧ t ≠ marked ∧ s ≠ t ∧
      ∀ N, count N a ≤ count N marked + count N s ∧
        count N b ≤ count N marked + count N t := by
  have third : ∀ u v : Fin 10, ∃ c : Fin 10, c ≠ u ∧ c ≠ v := by decide
  obtain ⟨c, ca, cb⟩ := third a b
  by_cases ma : marked = a
  · subst marked
    exact ⟨c, b, ca, Ne.symm hab, cb, fun N => by constructor <;> omega⟩
  by_cases mb : marked = b
  · subst marked
    exact ⟨a, c, hab, cb, Ne.symm ca, fun N => by constructor <;> omega⟩
  exact ⟨a, b, Ne.symm ma, Ne.symm mb, hab, fun N => by constructor <;> omega⟩

/-- Actual exceptional positions in the half-open window [start, start+width). -/
def windowExceptions {α : Type*} [DecidableEq α] (x : ℕ → α)
    (start width : ℕ) (a : α) : Finset ℕ :=
  (Ico start (start+width)).filter (fun i => x i ≠ a)

/-- If the overlap exceeds the sum of the two error counts then the two main
letters coincide. The windows may be shifted by any number of positions. -/
theorem overlapping_window_main_eq {α : Type*} [DecidableEq α] (x : ℕ → α)
    (start gap W : ℕ) (a b : α)
    (overlap : (windowExceptions x start W a).card +
      (windowExceptions x (start+gap) W b).card < W-gap) : a=b := by
  by_contra hab
  have sub : Ico (start+gap) (start+W) ⊆
      windowExceptions x start W a ∪ windowExceptions x (start+gap) W b := by
    intro i hi
    obtain ⟨lo, hi'⟩ := mem_Ico.mp hi
    by_cases same : x i=a
    · apply mem_union_right
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨lo, by omega⟩, by simpa [same] using hab⟩
    · apply mem_union_left
      exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, hi'⟩, same⟩
  have c := (card_le_card sub).trans (card_union_le _ _)
  rw [Nat.card_Ico] at c
  omega

/-- Adjacent W-windows with at most E exceptions each have one main letter. -/
theorem adjacent_window_main_eq {α : Type*} [DecidableEq α] (x : ℕ → α)
    (start W E : ℕ) (a b : α) (strict : 2*E < W-1)
    (left : (windowExceptions x start W a).card ≤ E)
    (right : (windowExceptions x (start+1) W b).card ≤ E) : a=b := by
  apply overlapping_window_main_eq x start 1 W a b
  omega

/-- If every sliding window from A through B has at most E exceptions, all of
its main letters are the one chosen at start A. -/
theorem window_main_eq_on {α : Type*} [DecidableEq α] (x main : ℕ → α)
    (A B W E : ℕ) (strict : 2*E < W-1)
    (few : ∀ i, A ≤ i → i ≤ B → (windowExceptions x i W (main i)).card ≤ E)
    (i : ℕ) (lo : A ≤ i) (hi : i ≤ B) : main A = main i := by
  obtain ⟨r, rfl⟩ := Nat.exists_eq_add_of_le lo
  induction r with
  | zero => simp
  | succ r ih =>
    have step := adjacent_window_main_eq x (A+r) W E (main (A+r)) (main (A+r+1)) strict
      (few _ (by omega) (by omega)) (few _ (by omega) (by omega))
    exact (ih (by omega) (by omega)).trans step

private theorem split_exceptions {α : Type*} [DecidableEq α] (x : ℕ → α)
    (A u v : ℕ) (a : α) : windowExceptions x A (u+v) a =
      windowExceptions x A u a ∪ windowExceptions x (A+u) v a := by
  ext i
  simp only [windowExceptions, mem_filter, mem_Ico, mem_union]
  constructor
  · rintro ⟨⟨lo, hi⟩, hx⟩
    by_cases first : i < A+u
    · exact Or.inl ⟨⟨lo, first⟩, hx⟩
    · exact Or.inr ⟨⟨by omega, by omega⟩, hx⟩
  · rintro (⟨⟨lo, hi⟩, hx⟩ | ⟨⟨lo, hi⟩, hx⟩) <;> exact ⟨⟨by omega, by omega⟩, hx⟩

/-- Count exceptions to one letter over J complete consecutive windows. -/
theorem tiled_window_exceptions_le {α : Type*} [DecidableEq α] (x : ℕ → α)
    (A W J E : ℕ) (a : α)
    (few : ∀ t<J, (windowExceptions x (A+t*W) W a).card ≤ E) :
    (windowExceptions x A (J*W) a).card ≤ J*E := by
  induction J with
  | zero => simp [windowExceptions]
  | succ J ih =>
    rw [Nat.succ_mul, split_exceptions, Nat.succ_mul]
    apply (card_union_le _ _).trans
    exact Nat.add_le_add (ih (fun t ht => few t (by omega))) (few J (by omega))

/-- Tail-inclusive count. All length-W windows in the segment are assumed
available. If the final piece is nonempty, its errors fit in the last complete
window inside the segment. -/
theorem segment_exceptions_le {α : Type*} [DecidableEq α] (x : ℕ → α)
    (A W J R E : ℕ) (a : α) (rem : R ≤ W) (length : W ≤ J*W+R)
    (few : ∀ i, A ≤ i → i+W ≤ A+J*W+R → (windowExceptions x i W a).card ≤ E) :
    (windowExceptions x A (J*W+R) a).card ≤ J*E + if R=0 then 0 else E := by
  have tiled := tiled_window_exceptions_le x A W J E a (by
    intro t ht
    have bound := Nat.mul_le_mul_right W (Nat.succ_le_of_lt ht)
    rw [Nat.succ_mul] at bound
    exact few _ (by omega) (by omega))
  by_cases empty : R=0
  · simpa [empty] using tiled
  rw [if_neg empty, split_exceptions]
  apply (card_union_le _ _).trans
  apply Nat.add_le_add tiled
  let last := A+J*W+R-W
  have ends : last+W=A+J*W+R := by dsimp [last]; omega
  have sub : windowExceptions x (A+J*W) R a ⊆ windowExceptions x last W a := by
    intro i hi
    simp only [windowExceptions, mem_filter, mem_Ico] at hi ⊢
    obtain ⟨⟨ll, hh⟩, hx⟩ := hi
    have left : last ≤ A+J*W := by dsimp [last]; omega
    exact ⟨⟨left.trans ll, by simpa [ends] using hh⟩, hx⟩
  exact (card_le_card sub).trans (few last (by dsimp [last]; omega) ends.le)

/-- If every window in a segment has its own main letter, it follows under
the strict overlap bound that the entire segment differs from the first
window's main letter in at most the rounded-up number of windows times E. -/
theorem sliding_segment_exceptions_le {α : Type*} [DecidableEq α] (x main : ℕ → α)
    (A W J R E : ℕ) (rem : R ≤ W) (length : W ≤ J*W+R) (strict : 2*E < W-1)
    (few : ∀ i, A ≤ i → i+W ≤ A+J*W+R → (windowExceptions x i W (main i)).card ≤ E) :
    (windowExceptions x A (J*W+R) (main A)).card ≤ J*E + if R=0 then 0 else E := by
  apply segment_exceptions_le x A W J R E (main A) rem length
  intro i lo hi
  have eq := window_main_eq_on x main A (A+J*W+R-W) W E strict
    (fun n hn hn' => few n hn (by omega)) i lo (by omega)
  rw [eq]
  exact few i lo hi

end DecimalBlocks.WeakDigitArithmetic
