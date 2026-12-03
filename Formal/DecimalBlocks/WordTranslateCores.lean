import DecimalBlocks.WordTripleCrop
import DecimalBlocks.WordTripleSharedNorm

namespace DecimalBlocks.WordTranslateCores

open Finset WordLibrarySums WordTripleCrop

/-- Cropping a long translation between actual decimal windows leaves the
cropped translation or its successor, modulo the short power of ten. -/
theorem actual_translate_crop {x : ℝ} {n h i j t : ℕ} {c : ℤ} (ht : t ≤ h)
    (hit : cell x (n+h) i + c ≡ cell x (n+h) j [ZMOD (10:ℤ)^(n+h)]) :
    let v := crop (10^n) (10^(h-t)) c
    let d := cell x n (j+t) - cell x n (i+t)
    (d ≡ v [ZMOD (10:ℤ)^n]) ∨ (d ≡ v+1 [ZMOD (10:ℤ)^n]) := by
  have early := crop_window x n h i t ht
  have late := crop_window x n h j t ht
  rcases decimal_crop ht hit with plain | carry
  · left
    have eq := (late.symm.trans plain.symm).sub early.symm
    simpa using eq
  · right
    have eq := (late.symm.trans carry.symm).sub early.symm
    convert eq using 1
    dsimp
    abel

variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- Late words whose difference from an early word is q. -/
def fiber (A S : Finset G) (q : G) : Finset G :=
  A.filter (fun a => a - q ∈ S)

/-- Two distinct translates of an early Sidon set overlap in at most one word.
The Sidon assumption is expressed as uniqueness of nonzero ordered differences. -/
theorem fiber_overlap (A S : Finset G)
    (sidon : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S,
      u ≠ v → u - v = w - z → u = w) {q q' : G} (different : q ≠ q') :
    (fiber A S q ∩ fiber A S q').card ≤ 1 := by
  apply card_le_one.mpr
  intro a ha b hb
  obtain ⟨haq,haq'⟩ := mem_inter.mp ha
  obtain ⟨hbq,hbq'⟩ := mem_inter.mp hb
  have recover := sidon _ (mem_filter.mp haq).2 _ (mem_filter.mp haq').2
    _ (mem_filter.mp hbq).2 _ (mem_filter.mp hbq').2
    (fun he => different (sub_right_inj.mp he)) (by abel)
  exact sub_left_inj.mp recover

/-- A short dictionary much smaller than r² can support at most 2|A|/r
different translations with r or more matches, uniformly over all origins. -/
theorem dense_translate_count (A S Q : Finset G) (r : ℕ)
    (small : 2*A.card < r*r)
    (sidon : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S,
      u ≠ v → u - v = w - z → u = w)
    (dense : ∀ q ∈ Q, r ≤ (fiber A S q).card) :
    Q.card*r ≤ 2*A.card := by
  have bound (T : Finset G) (sub : T ⊆ Q) :
      T.card*r ≤ A.card + T.card.choose 2 := by
    have count := WordTripleSharedNorm.few_shared_neighbours T (fiber A S)
      (fun _ _ h => fiber_overlap A S sidon h)
    have inc : T.biUnion (fiber A S) ⊆ A := by
      intro a ha
      obtain ⟨_,_,hq⟩ := mem_biUnion.mp ha
      exact (mem_filter.mp hq).1
    have lower := sum_le_sum (s := T) (fun q hq => dense q (sub hq))
    simpa using lower.trans (count.trans (Nat.add_le_add_right (card_le_card inc) _))
  have doubleChoose (v : ℕ) : 2 * v.choose 2 ≤ v*v := by
    rw [Nat.choose_two_right]
    exact (Nat.mul_div_le _ _).trans (Nat.mul_le_mul_left v (Nat.sub_le _ _))
  have below : Q.card < r := by
    by_contra! large
    obtain ⟨T,sub,eq⟩ := exists_subset_card_eq large
    have bins := bound T sub
    rw [eq] at bins
    have overlap := doubleChoose r
    omega
  have bins := bound Q (by rfl)
  have overlap := (doubleChoose Q.card).trans (Nat.mul_le_mul_left Q.card below.le)
  omega

/-- Among 2r carry-ambiguous rows with distinct early words, one of the two
possible short translations occurs on at least r distinct late words. -/
theorem rich_crop_label {ι : Type*} [One G]
    (rows : Finset ι) (A S : Finset G) (u w : ι → G) (v : G) (r : ℕ)
    (many : 2*r ≤ rows.card) (early : ∀ i ∈ rows, u i ∈ S)
    (late : ∀ i ∈ rows, w i ∈ A) (unique : (rows : Set ι).InjOn u)
    (carry : ∀ i ∈ rows, w i - u i = v ∨ w i - u i = v+1) :
    r ≤ (fiber A S v).card ∨ r ≤ (fiber A S (v+1)).card := by
  classical
  have one (q : G) :
      (rows.filter (fun i => w i - u i = q)).card ≤ (fiber A S q).card := by
    apply card_le_card_of_injOn w
    · intro i hi
      obtain ⟨mem,eq⟩ := mem_filter.mp hi
      apply mem_filter.mpr
      exact ⟨late i mem, by simpa [← eq] using early i mem⟩
    · intro i hi j hj eq
      obtain ⟨mi,hi⟩ := mem_filter.mp hi
      obtain ⟨mj,hj⟩ := mem_filter.mp hj
      apply unique mi mj
      rw [eq] at hi
      exact sub_right_inj.mp (hi.trans hj.symm)
  have incl : rows ⊆ rows.filter (fun i => w i-u i=v) ∪ rows.filter (fun i => w i-u i=v+1) := by
    intro i hi
    rcases carry i hi with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,h⟩)
    · exact mem_union_right _ (mem_filter.mpr ⟨hi,h⟩)
  have total := (card_le_card incl).trans (card_union_le _ _)
  have first := one v
  have second := one (v+1)
  omega

/-- The crops of every long translation together have a single cardinality
budget. Adjacent labels are counted even when the carry differs between rows. -/
theorem pooled_crop_count [One G] (A S V : Finset G) (r : ℕ)
    (small : 2*A.card < r*r)
    (sidon : ∀ u ∈ S, ∀ v ∈ S, ∀ w ∈ S, ∀ z ∈ S,
      u ≠ v → u - v = w - z → u = w)
    (rich : ∀ v ∈ V, r ≤ (fiber A S v).card ∨ r ≤ (fiber A S (v+1)).card) :
    V.card*r ≤ 4*A.card := by
  let Q := (V ∪ V.image (fun v => v+1)).filter (fun q => r ≤ (fiber A S q).card)
  have count := dense_translate_count A S Q r small sidon (fun _ hq => (mem_filter.mp hq).2)
  have inc : V ⊆ Q ∪ Q.image (fun q => q-1) := by
    intro v hv
    rcases rich v hv with h | h
    · exact mem_union_left _ (mem_filter.mpr ⟨mem_union_left _ hv,h⟩)
    · apply mem_union_right
      apply mem_image.mpr
      exact ⟨v+1,mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem _ hv),h⟩,by abel⟩
  have twice := (card_le_card inc).trans ((card_union_le _ _).trans
    (Nat.add_le_add_left card_image_le _))
  have product := Nat.mul_le_mul_right r twice
  rw [Nat.add_mul] at product
  omega

private theorem two_equal_windows {α : Type*} {ℓ : ℕ} (word : ℕ → α)
    (V : Finset (Fin ℓ → α)) (s : ℕ)
    (inV : ∀ t ≤ V.card, (fun j : Fin ℓ => word (s+t+j)) ∈ V) :
    ∃ a b, s ≤ a ∧ a < b ∧ b ≤ s+V.card ∧
      ∀ j < ℓ, word (a+j) = word (b+j) := by
  classical
  obtain ⟨i,hi,k,hk,ne,same⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (s := range (V.card+1)) (t := V) (f := fun t j => word (s+t+j))
    (by simp) (fun t ht => inV t (Nat.le_of_lt_succ (mem_range.mp ht)))
  have hi' : i ≤ V.card := Nat.le_of_lt_succ (mem_range.mp hi)
  have hk' : k ≤ V.card := Nat.le_of_lt_succ (mem_range.mp hk)
  rcases lt_or_gt_of_ne ne with lo | lo
  · exact ⟨s+i,s+k,by omega,by omega,by omega,
      fun j hj => congrFun same (⟨j,hj⟩ : Fin ℓ)⟩
  · exact ⟨s+k,s+i,by omega,by omega,by omega,
      fun j hj => congrFun same.symm (⟨j,hj⟩ : Fin ℓ)⟩

/-- A word of length ℓ+h with all its ℓ-windows in a dictionary of size K
has a single period at most K on the interval [K,ℓ+h−K). A repeat near
each new digit extends the first period, even when h is much longer than ℓ. -/
theorem word_core_period {α : Type*} {ℓ h : ℕ} (word : ℕ → α)
    (V : Finset (Fin ℓ → α))
    (room : 2*V.card ≤ h) (overlap : 2*V.card ≤ ℓ)
    (inV : ∀ t ≤ h, (fun j : Fin ℓ => word (t+j)) ∈ V) :
    ∃ p, 0 < p ∧ p ≤ V.card ∧
      ∀ k, V.card ≤ k → k+p < ℓ+h-V.card → word k = word (k+p) := by
  obtain ⟨a,b,_,ab,bmax,first⟩ := two_equal_windows word V 0
    (fun t ht => by simpa using inV t (by omega))
  let p := b-a
  have hp : 0 < p := by dsimp [p]; omega
  have pmax : p ≤ V.card := by dsimp [p]; omega
  have early (k : ℕ) (lo : a ≤ k) (hi : k < a+ℓ) : word k = word (k+p) := by
    have he := first (k-a) (by omega)
    convert he using 2 <;> dsimp [p] <;> omega
  have extend (k : ℕ) : a ≤ k → k+p < ℓ+h-V.card → word k = word (k+p) := by
    induction k using Nat.strong_induction_on with
    | h k ih =>
      intro lo hi
      by_cases front : k < a+ℓ
      · exact early k lo front
      · let s := min (k-V.card) (h-V.card)
        obtain ⟨c,d,cmin,cd,dmax,second⟩ := two_equal_windows word V s
          (fun t ht => inV _ (by dsimp [s]; omega))
        let q := d-c
        have hq : 0 < q := by dsimp [q]; omega
        have dk : d ≤ k := by dsimp [s] at *; omega
        have ac : a ≤ c := by dsimp [s] at *; omega
        have far : k+p < d+ℓ := by dsimp [s] at *; omega
        have late (j : ℕ) (bottom : c ≤ j) (upper : j < c+ℓ) : word j = word (j+q) := by
          have he := second (j-c) (by omega)
          convert he using 2 <;> dsimp [q] <;> omega
        have base : c ≤ k-q := by dsimp [q]; omega
        have top : k-q+p < c+ℓ := by dsimp [q]; omega
        have left := late (k-q) base (by omega)
        have right := late (k-q+p) (by omega) top
        have mid := ih (k-q) (by omega) (by omega) (by omega)
        rw [show k-q+q=k by omega] at left
        rw [show k-q+p+q=k+p by omega] at right
        exact left.symm.trans (mid.trans right)
  exact ⟨p,hp,pmax,fun k lo hi => extend k (by omega) hi⟩

end DecimalBlocks.WordTranslateCores
