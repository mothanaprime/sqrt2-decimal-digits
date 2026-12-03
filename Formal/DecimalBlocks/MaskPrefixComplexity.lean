import Mathlib.Tactic

/-! A word cylinder [a,a+w) after shifting z by i/q tests whether
the lattice label i lies in [q(a-z), q(a-z)+qw) modulo q. We use
half-open arcs throughout. The omitted label may vary at every step. -/

namespace DecimalBlocks.MaskPrefixComplexity

def lit (q : ℤ) (a w : ℝ) (i : ℤ) : Prop :=
  ∃ n : ℤ, a + n*(q:ℝ) ≤ i ∧ (i:ℝ) < a + n*(q:ℝ) + w

def inArc (a w z : ℝ) : Prop :=
  ∃ n : ℤ, a+n ≤ z ∧ z < a+n+w

theorem shifted_arc {q : ℤ} (hq : 0 < (q:ℝ)) (a w z : ℝ) (i : ℤ) :
    lit q (q*(a-z)) (q*w) i ↔ inArc a w (z+i/q) := by
  unfold lit inArc
  refine exists_congr fun n => ?_
  have lower := le_div_iff₀ (a := a+n-z) (b := (i:ℝ)) hq
  have upper := div_lt_iff₀ (a := a+n+w-z) (b := (i:ℝ)) hq
  constructor
  · rintro ⟨l,h⟩
    have l' := lower.mpr (by linarith)
    have h' := upper.mpr (by linarith)
    constructor <;> linarith
  · rintro ⟨l,h⟩
    have l' := lower.mp (by linarith)
    have h' := upper.mp (by linarith)
    constructor <;> linarith

theorem change_lift (q : ℤ) (a w : ℝ) (i n : ℤ) :
    lit q (a+n*(q:ℝ)) w i ↔ lit q a w i := by
  constructor
  · rintro ⟨k, hl, hu⟩
    refine ⟨n+k, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨k, hl, hu⟩
    refine ⟨k-n, ?_, ?_⟩ <;> push_cast <;> linarith

theorem same_label {q i j : ℤ} {a w : ℝ} (eqn : i ≡ j [ZMOD q])
    (hi : lit q a w i) : lit q a w j := by
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.mp eqn
  obtain ⟨n, hl, hu⟩ := hi
  have h : (j:ℝ)-i = (q:ℝ)*m := by exact_mod_cast hm
  refine ⟨n+m, ?_, ?_⟩ <;> push_cast <;> linarith

private theorem outside_gap {q i : ℤ} {a w : ℝ}
    (hq : 0 ≤ (q:ℝ)) (hl : a+w-q ≤ (i:ℝ)) (hu : (i:ℝ) < a) :
    ¬lit q a w i := by
  rintro ⟨n, lower, upper⟩
  by_cases hn : 0 ≤ n
  · have hn' : 0 ≤ (n:ℝ) := by exact_mod_cast hn
    linarith [mul_nonneg hn' hq]
  · have hn' : (n:ℝ) ≤ -1 := by exact_mod_cast (show n ≤ -1 by omega)
    linarith [mul_le_mul_of_nonneg_right hn' hq]

/-- Taking ceilings at the two outside ends of the difference arcs gives
opposite observations, even when an endpoint is itself a grid point. -/
theorem opposite_witnesses {q : ℤ} {a b w : ℝ}
    (hw : 1 ≤ w) (sep : a+1 ≤ b) (fits : b+w ≤ a+q) :
    ∃ i j : ℤ, (lit q a w i ∧ ¬lit q b w i) ∧ (lit q b w j ∧ ¬lit q a w j) := by
  have hq : 0 ≤ (q:ℝ) := by linarith
  have i₁ := Int.le_ceil a
  have i₂ := Int.ceil_lt_add_one a
  have j₁ := Int.le_ceil (b+w-1)
  have j₂ := Int.ceil_lt_add_one (b+w-1)
  refine ⟨⌈a⌉, ⌈b+w-1⌉, ⟨⟨0, ?_, ?_⟩, outside_gap hq ?_ ?_⟩,
    ⟨⟨0, ?_, ?_⟩, ?_⟩⟩
  · rw [Int.cast_zero, zero_mul, add_zero]; exact i₁
  · rw [Int.cast_zero, zero_mul, add_zero]; linarith
  · linarith
  · linarith
  · rw [Int.cast_zero, zero_mul, add_zero]; linarith
  · rw [Int.cast_zero, zero_mul, add_zero]; linarith
  · intro h
    have lifted := (change_lift q a w ⌈b+w-1⌉ 1).mpr h
    rw [Int.cast_one, one_mul] at lifted
    exact outside_gap hq (by linarith) (by linarith) lifted

/-- Even if an arbitrary single residue is deleted, a distinguishing
label survives. -/
theorem deleted_label {q missing : ℤ} {a b w : ℝ}
    (hw : 1 ≤ w) (sep : a+1 ≤ b) (fits : b+w ≤ a+q)
    (same : ∀ i : ℤ, ¬ i ≡ missing [ZMOD q] → (lit q a w i ↔ lit q b w i)) :
    False := by
  obtain ⟨i,j,⟨ia,ib⟩,jb,ja⟩ := opposite_witnesses hw sep fits
  have hi : i ≡ missing [ZMOD q] := by
    by_contra h
    exact ib ((same i h).mp ia)
  have hj : j ≡ missing [ZMOD q] := by
    by_contra h
    exact ja ((same j h).mpr jb)
  exact ja (same_label (hi.trans hj.symm) ia)

theorem phase_close {q missing : ℤ} {a b w : ℝ}
    (hw : 1 ≤ w) (half : 2*w ≤ (q:ℝ))
    (same : ∀ i : ℤ, ¬ i ≡ missing [ZMOD q] → (lit q a w i ↔ lit q b w i)) :
    ∃ n : ℤ, |b-a-n*(q:ℝ)| < 1 := by
  have hq : 0 < (q:ℝ) := by linarith
  let n := round ((b-a)/(q:ℝ))
  have hn : |(b-a)/(q:ℝ) - n| ≤ 1/2 := abs_sub_round _
  obtain ⟨lo,hi⟩ := abs_le.mp hn
  have L := (le_div_iff₀ hq).mp (show -(1/2:ℝ)+n ≤ (b-a)/(q:ℝ) by linarith)
  have U := (div_le_iff₀ hq).mp (show (b-a)/(q:ℝ) ≤ 1/2+n by linarith)
  let c := b+(-n:ℤ)*(q:ℝ)
  have hc : c = b-(n:ℝ)*q := by simp [c, sub_eq_add_neg]
  have shifted : ∀ i : ℤ, ¬ i ≡ missing [ZMOD q] → (lit q a w i ↔ lit q c w i) :=
    fun i h => (same i h).trans (change_lift q b w i (-n)).symm
  refine ⟨n, abs_lt.mpr ⟨?_, ?_⟩⟩
  · by_contra! h
    exact deleted_label (missing := missing) (a := c) (b := a) hw
      (by linarith) (by linarith) (fun i hi' => (shifted i hi').symm)
  · by_contra! h
    exact deleted_label hw (by linarith) (by linarith) shifted

private theorem agree_integer {z : ℝ} {m n : ℤ}
    (h : |z-m| < 10/11) (g : |z-n| < 1/11) : m = n := by
  rw [abs_lt] at h g
  have l : m < n+1 := by exact_mod_cast (show (m:ℝ) < n+1 by linarith)
  have u : n < m+1 := by exact_mod_cast (show (n:ℝ) < m+1 by linarith)
  omega

/-- The strict bound handles the critical case q = 11. -/
theorem propagate (z : ℝ) (N : ℕ)
    (near : ∀ j ≤ N, ∃ n : ℤ, |10^j*z-n| < 1/11) :
    ∃ m : ℤ, |10^N*(z-m)| < 1/11 := by
  induction N with
  | zero => simpa using near 0 le_rfl
  | succ N ih =>
    obtain ⟨m, hm⟩ := ih (fun j hj => near j (by omega))
    obtain ⟨n, hn⟩ := near (N+1) le_rfl
    have prev : |(10:ℝ)^(N+1)*z-(((10:ℤ)^(N+1)*m:ℤ):ℝ)| < 10/11 := by
      push_cast
      rw [abs_lt] at hm ⊢
      rw [pow_succ]
      constructor <;> linarith
    have eqn := agree_integer prev hn
    rw [←eqn] at hn
    push_cast at hn
    exact ⟨m, by rwa [mul_sub]⟩

theorem floors_adjacent {X Y : ℝ} {m : ℤ} (close : |X-Y-m| < 1) :
    |⌊X⌋-⌊Y⌋-m| ≤ 1 := by
  rw [abs_lt] at close
  have l : ⌊Y⌋ + m < ⌊X⌋ + 2 := by
    exact_mod_cast (show (⌊Y⌋:ℝ)+m < (⌊X⌋:ℝ)+2 by
      linarith [Int.floor_le Y, Int.lt_floor_add_one X])
  have u : ⌊X⌋ < ⌊Y⌋ + m + 2 := by
    exact_mod_cast (show (⌊X⌋:ℝ) < (⌊Y⌋:ℝ)+m+2 by
      linarith [Int.floor_le X, Int.lt_floor_add_one Y])
  rw [abs_le]
  omega

/-- N+1 matching observations force the N+k digit prefixes to be equal
or cyclically adjacent when 10^k ≤ q. Both the arc and omitted label
may change. For a k-digit word take w = q/10^k in scaled coordinates. -/
theorem mask_prefix (q : ℤ) (hq : 11 ≤ (q:ℝ)) (w x y : ℝ)
    (hw : 1 ≤ w) (half : 2*w ≤ (q:ℝ)) (N k : ℕ) (hk : (10:ℝ)^k ≤ q)
    (same : ∀ j ≤ N, ∃ (missing : ℤ) (a : ℝ),
      ∀ i : ℤ, ¬ i ≡ missing [ZMOD q] →
        (lit q (a-q*(10^j*x)) w i ↔ lit q (a-q*(10^j*y)) w i)) :
    ∃ m : ℤ, |⌊10^(N+k)*x⌋ - ⌊10^(N+k)*y⌋ - 10^(N+k)*m| ≤ 1 := by
  have scaled : ∀ j ≤ N, ∃ n : ℤ,
      |10^j*(x-y)-n| < 1/11 ∧ (q:ℝ)*|10^j*(x-y)-n| < 1 := by
    intro j hj
    obtain ⟨missing,a,obs⟩ := same j hj
    obtain ⟨n,h⟩ := phase_close hw half obs
    have eqn : a-q*(10^j*y)-(a-q*(10^j*x))-n*(q:ℝ) =
        (q:ℝ)*(10^j*(x-y)-n) := by ring
    rw [eqn, abs_mul, abs_of_nonneg (by linarith : 0 ≤ (q:ℝ))] at h
    exact ⟨n, by linarith [mul_le_mul_of_nonneg_right hq (abs_nonneg (10^j*(x-y)-(n:ℝ)))], h⟩
  obtain ⟨m,hm⟩ := propagate (x-y) N (by
    intro j hj
    obtain ⟨n,h,_⟩ := scaled j hj
    exact ⟨n,h⟩)
  obtain ⟨n,hn,sharp⟩ := scaled N le_rfl
  have tight : |10^N*(x-y)-(((10:ℤ)^N*m:ℤ):ℝ)| < 10/11 := by
    push_cast
    rw [←mul_sub]
    linarith
  rw [←agree_integer tight hn] at sharp
  push_cast at sharp
  have last := lt_of_le_of_lt (mul_le_mul_of_nonneg_right hk
    (abs_nonneg ((10:ℝ)^N*(x-y)-10^N*m))) sharp
  refine ⟨m, floors_adjacent ?_⟩
  push_cast
  rw [show (10:ℝ)^(N+k)*x-10^(N+k)*y-10^(N+k)*m =
        10^k*(10^N*(x-y)-10^N*m) by rw [pow_add]; ring,
      abs_mul, abs_of_nonneg (by positivity : 0 ≤ (10:ℝ)^k)]
  exact last

/-- Direct word-cylinder version, permitting an arbitrary left endpoint
at each time. Take it to be the numerical word divided by 10^k. -/
theorem word_mask_prefix (N k : ℕ) (hk : 1 ≤ k) (q : ℤ)
    (modulus : q = 10^k+1) (x y : ℝ)
    (same : ∀ j ≤ N, ∃ (missing : ℤ) (a : ℝ),
      ∀ i : ℤ, ¬ i ≡ missing [ZMOD q] →
        (inArc a (1/10^k) (10^j*x+i/q) ↔ inArc a (1/10^k) (10^j*y+i/q))) :
    ∃ m : ℤ, |⌊10^(N+k)*x⌋ - ⌊10^(N+k)*y⌋ - 10^(N+k)*m| ≤ 1 := by
  have power : 10 ≤ (10:ℝ)^k := by
    simpa using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hk
  have eqn : (q:ℝ) = 10^k+1 := by exact_mod_cast modulus
  have positive : (0:ℝ) < q := by linarith
  have denom : 0 < (10:ℝ)^k := by positivity
  have hw : 1 ≤ (q:ℝ)*(1/10^k) := by
    rw [←mul_div_assoc, le_div_iff₀ denom]
    linarith
  have half : 2*((q:ℝ)*(1/10^k)) ≤ q := by
    rw [←mul_div_assoc, ←mul_div_assoc, div_le_iff₀ denom]
    nlinarith
  apply mask_prefix q (by linarith) _ x y hw half N k (by linarith)
  intro j hj
  obtain ⟨missing,a,obs⟩ := same j hj
  refine ⟨missing, q*a, ?_⟩
  intro i hi
  rw [←mul_sub, ←mul_sub, shifted_arc positive, shifted_arc positive]
  exact obs i hi

/-- For an interior target suffix w and nonzero last-block difference c,
both carry choices can avoid w in *both* interpretations. Only the ends
of the two carry intervals are needed when the radix B is even. -/
theorem suffix_both_carries {B w c : ℤ} (evenB : Even B)
    (hw : 0 < w) (hw' : w < B-1) (hc : 0 < c) (hc' : c < B)
    (e : ℤ) (he : e = 0 ∨ e = 1) :
    ∃ z y : ℤ, 0 ≤ z ∧ z < B ∧ 0 ≤ y ∧ y < B ∧
      z ≠ w ∧ y ≠ w ∧ z+c = B*e+y := by
  obtain ⟨b,hb⟩ := evenB
  rcases he with rfl | rfl
  · by_cases h : c = w
    · exact ⟨B-1-c,B-1,by simp only [mul_zero]; omega⟩
    · exact ⟨0,c,le_rfl,by omega,hc.le,hc',hw.ne,h,by ring⟩
  · by_cases h : c-1 = w
    · exact ⟨B-c,0,by simp only [mul_one]; omega⟩
    · exact ⟨B-1,c-1,by simp only [mul_one]; omega⟩

/-- Removing the chosen block leaves a new signed difference d' that
again satisfies the nonzero hypothesis. The equation records the exact
integer decomposition, including wraparound and negative differences. -/
theorem suffix_continue {B w d : ℤ} (evenB : Even B)
    (hw : 0 < w) (hw' : w < B-1) (hd : d % B ≠ 0) :
    ∃ z y d' : ℤ, 0 ≤ z ∧ z < B ∧ 0 ≤ y ∧ y < B ∧
      z ≠ w ∧ y ≠ w ∧ z+d = B*d'+y ∧ d' % B ≠ 0 := by
  have pos : 0 < B := by omega
  have he : ∃ e : ℤ, (e = 0 ∨ e = 1) ∧ (d/B+e) % B ≠ 0 := by
    by_cases h : (d/B) % B = 0
    · refine ⟨1, Or.inr rfl, ?_⟩
      have hone : (1:ℤ) % B = 1 := Int.emod_eq_of_lt (by omega) (by omega)
      rw [Int.add_emod, h, zero_add, hone, hone]
      decide
    · exact ⟨0, Or.inl rfl, by simpa using h⟩
  obtain ⟨e,he,rem⟩ := he
  obtain ⟨z,y,lz,uz,ly,uy,nz,ny,h⟩ :=
    suffix_both_carries evenB hw hw'
      (show 0 < d % B from lt_of_le_of_ne (Int.emod_nonneg _ pos.ne') (Ne.symm hd))
      (Int.emod_lt_of_pos _ pos) e he
  refine ⟨z,y,d/B+e,lz,uz,ly,uy,nz,ny,?_,rem⟩
  rw [mul_add]
  linarith [Int.emod_add_ediv d B]

/-- In a correct group of AS+1 aligned blocks, encode each actual word
by the automaton state and its rank among the at most A possibilities
for that state's report. The repeated word has block gap in [1,AS]. -/
theorem aligned_block_repeat {A S : ℕ} {Word : Type*}
    (word : Fin (A*S+1) → Word) (state : Fin (A*S+1) → Fin S)
    (rank : Fin (A*S+1) → Fin A)
    (decode : ∀ i j, state i = state j → rank i = rank j → word i = word j) :
    ∃ i j, i < j ∧ j.val ≤ i.val+A*S ∧ word i = word j := by
  obtain ⟨i,j,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i => (rank i, state i)) (by simp)
  have same := decode i j (congrArg Prod.snd eq) (congrArg Prod.fst eq)
  rcases lt_or_gt_of_ne ne with h | h
  · exact ⟨i,j,h,by omega,same⟩
  · exact ⟨j,i,h,by omega,same.symm⟩

end DecimalBlocks.MaskPrefixComplexity
