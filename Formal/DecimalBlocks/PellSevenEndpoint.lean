import DecimalBlocks.QuadraticEntropy
import DecimalBlocks.SingleOrbitLanguage
import DecimalBlocks.WordValue

namespace DecimalBlocks.QuadraticEntropy

open Finset SingleOrbitLanguage

/-- From position T on, avoiding digit seven bounds the initial word sample
by the T earlier starts plus all length-k words over the other nine digits. -/
theorem finite_no_seven_words (s : DigitStream) (T N k : ℕ) (avoid : ∀ n≥T, s n ≠ 7) :
    ((range N).image (wordAt s k)).card ≤ T+9^k := by
  classical
  let letters := (univ : Finset (Fin 10)).erase 7
  let late := Fintype.piFinset (fun _ : Fin k => letters)
  let early := (range T).image (wordAt s k)
  have sub : (range N).image (wordAt s k) ⊆ early ∪ late := by
    intro w hw
    obtain ⟨i,_,rfl⟩ := mem_image.mp hw
    by_cases ini : i<T
    · exact mem_union_left _ (mem_image_of_mem _ (mem_range.mpr ini))
    · apply mem_union_right _ (Fintype.mem_piFinset.mpr _)
      intro j
      exact mem_erase_of_ne_of_mem (avoid (i+j.val) (by omega)) (mem_univ _)
  have earlyCap : early.card ≤ T := by simpa [early] using card_image_le (s:=range T) (f:=wordAt s k)
  have lateSize : late.card = 9^k := by
    rw [Fintype.card_piFinset_const]
    rfl
  have h := (card_le_card sub).trans (card_union_le early late)
  omega

/-- The Pell bound restricts to any finite set of sampled starts, for every
shift whose orbit under multiplication by ten has constant fractional part. -/
theorem sample_pell_words (t : ℝ)
    (periodic : ∀ n : ℕ, ∃ z : ℤ, (10:ℝ)^n*t=t+z) (hx : 0≤Real.sqrt 2-t)
    (p q : ℤ) (hp : 0≤p) (hq : 0<q) (pell : p^2+1=2*q^2)
    (N k : ℕ) (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2) (S : Finset ℕ) (sample : S ⊆ range N) :
    S.card^2 ≤ (S.image (wordAt (realDigitStream (Real.sqrt 2-t)) k)).card *
      (closePairs p q N k).card := by
  classical
  let x := Real.sqrt 2-t
  let s := realDigitStream x
  let C := ((S ×ˢ S).filter (fun ij => wordAt s k ij.1 = wordAt s k ij.2))
  have sub : C ⊆ closePairs p q N k := by
    intro ij hij
    obtain ⟨mem,eq⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp mem
    have equal : radixBlock 10 ij.1 k (Real.sqrt 2-t) = radixBlock 10 ij.2 k (Real.sqrt 2-t) := by
      rw [←wordValue_digits _ hx,←wordValue_digits _ hx]
      exact congrArg (fun w => (wordValue w:ℤ)) eq
    obtain ⟨r,z,repr,near,_⟩ := equal_periodic_blocks_pell t periodic
      p q hp hq pell ij.1 ij.2 k N (mem_range.mp (sample hi)).le (mem_range.mp (sample hj)).le scale equal
    exact mem_filter.mpr ⟨mem_product.mpr ⟨sample hi,sample hj⟩,z,repr ▸ near⟩
  have init := word_collision_bound S (wordAt s k)
  exact init.trans (Nat.mul_le_mul_left _ (card_le_card sub))

/-- A hypothetical last seven in sqrt(2) forces the *same* signed modular
pair count to exceed N²/(T+9^k), with coefficient one in front of 9^k. -/
theorem no_seven_pell_lower (T : ℕ)
    (avoid : ∀ n≥T, decimalDigit (Real.sqrt 2) n ≠ 7)
    (p q : ℤ) (hp : 0≤p) (hq : 0<q) (pell : p^2+1=2*q^2)
    (N k : ℕ) (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2) :
    N^2 ≤ (T+9^k) * (closePairs p q N k).card := by
  let s := realDigitStream (Real.sqrt 2)
  have tail (n : ℕ) (hn : T≤n) : s n ≠ 7 := fun eq => avoid n hn (congrArg Fin.val eq)
  have estimate := sample_pell_words 0 (fun _ => ⟨0,by simp⟩) (by simp)
    p q hp hq pell N k scale (range N) (by rfl)
  simp only [sub_zero] at estimate
  rw [card_range] at estimate
  exact estimate.trans (Nat.mul_le_mul_right _ (finite_no_seven_words s T N k tail))

/-- Number of positions in the finite prefix at which the digit is seven. -/
def sevenCount (s : DigitStream) (M : ℕ) : ℕ := ((range M).filter (fun n => s n = 7)).card

/-- A marked position removes at most k starting positions of k-windows. -/
theorem clean_starts_bound (bad : ℕ → Prop) [DecidablePred bad] (N k : ℕ) :
    N-k*((range (N+k)).filter bad).card ≤
      ((range N).filter (fun i => ∀ j : Fin k, ¬bad (i+j.val))).card := by
  classical
  let S := (range N).filter (fun i => ∀ j : Fin k, ¬bad (i+j.val))
  let H := (range (N+k)).filter bad
  let marked := (H ×ˢ range k).image (fun pos => pos.1-pos.2)
  have cover : range N ⊆ S ∪ marked := by
    intro i hi
    by_cases clean : ∀ j : Fin k, ¬bad (i+j.val)
    · exact mem_union_left _ (mem_filter.mpr ⟨hi,clean⟩)
    · push_neg at clean
      obtain ⟨j,hj⟩ := clean
      apply mem_union_right _ (mem_image.mpr _)
      have iN := mem_range.mp hi
      exact ⟨(i+j.val,j.val),mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),hj⟩,
        mem_range.mpr j.isLt⟩,by simp⟩
  have markedSize : marked.card ≤ k*((range (N+k)).filter bad).card := by
    apply card_image_le.trans
    rw [card_product,card_range,Nat.mul_comm]
  have count := (card_le_card cover).trans (card_union_le S marked)
  rw [card_range] at count
  change N-k*((range (N+k)).filter bad).card ≤ S.card
  omega

/-- Restricting the collision inequality to seven-free windows controls how
many positions can be covered by the sevens really present. Subtraction is
in the naturals, so the left side vanishes if k times the count exceeds N. -/
theorem seven_frequency_pell
    (p q : ℤ) (hp : 0≤p) (hq : 0<q) (pell : p^2+1=2*q^2)
    (N k : ℕ) (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2) :
    (N-k*sevenCount (realDigitStream (Real.sqrt 2)) (N+k))^2 ≤
      9^k * (closePairs p q N k).card := by
  classical
  let s := realDigitStream (Real.sqrt 2)
  let S := (range N).filter (fun i => ∀ j : Fin k, s (i+j.val) ≠ 7)
  have inside : S ⊆ range N := filter_subset ..
  have want : N-k*sevenCount s (N+k) ≤ S.card := clean_starts_bound (fun n => s n = 7) N k
  let cleanWords := Fintype.piFinset (fun _ : Fin k => (univ : Finset (Fin 10)).erase 7)
  have allClean : S.image (wordAt s k) ⊆ cleanWords := by
    intro w hw
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hw
    apply Fintype.mem_piFinset.mpr
    intro j
    exact mem_erase_of_ne_of_mem ((mem_filter.mp hi).2 j) (mem_univ _)
  have csize : cleanWords.card=9^k := by rw [Fintype.card_piFinset_const]; rfl
  have estimate := sample_pell_words 0 (fun _ => ⟨0,by simp⟩) (by simp)
    p q hp hq pell N k scale S inside
  simp only [sub_zero] at estimate
  exact (Nat.pow_le_pow_left want 2).trans
    (estimate.trans (Nat.mul_le_mul_right _ ((card_le_card allClean).trans csize.le)))

end DecimalBlocks.QuadraticEntropy
