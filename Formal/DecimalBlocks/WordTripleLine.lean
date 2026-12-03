import DecimalBlocks.WordTriplePeriodic

namespace DecimalBlocks.WordTripleLine

open Finset

private theorem scale_step {a b : ℕ} (h : a < b) :
    10*(10:ℝ)^a ≤ 10^b := by
  simpa [pow_succ,mul_comm] using
    (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) (Nat.succ_le_of_lt h))

private theorem rigid {a b : ℕ} {D : ℝ}
    (la : D ≤ 2*(10:ℝ)^a) (ua : (10:ℝ)^a ≤ 2*D)
    (lb : D ≤ 2*(10:ℝ)^b) (ub : (10:ℝ)^b ≤ 2*D) : a=b := by
  rcases lt_trichotomy a b with h | h | h
  · have pos : 0 < (10:ℝ)^a := by positivity
    linarith [scale_step h]
  · exact h
  · have pos : 0 < (10:ℝ)^b := by positivity
    linarith [scale_step h]

private theorem pow_inj {a b : ℕ} (h : (10:ℝ)^a = 10^b) : a=b := by
  have hp : 0 ≤ (10:ℝ)^a := by positivity
  apply rigid (D := (10:ℝ)^a) <;> linarith

private theorem bounds (X T u v : ℝ) (hX : 10 ≤ X) (ht : 0 ≤ T)
    (line : (X-1)*T = u*X+v) :
    (2*|v| ≤ |u| * X → |u| / 2≤T ∧ T≤5*|u| / 3) ∧
    (2*|u| * X ≤ |v| → |v| / 2≤T*X ∧ T*X≤5*|v| / 3) := by
  have xpos : 0 < X := by linarith
  have leftNonneg : 0 ≤ (X-1)*T := mul_nonneg (by linarith) ht
  have mag : |u*X+v| = (X-1)*T := by rw [←line, abs_of_nonneg leftNonneg]
  have bx : |u*X| = |u| * X := by rw [abs_mul, abs_of_pos xpos]
  have upper := abs_add_le (u*X) v
  rw [mag,bx] at upper
  have loA : |u| * X ≤ (X-1)*T+|v| := by
    have h := abs_sub (u*X+v) v
    simpa [mag,bx] using h
  have loB : |v| ≤ (X-1)*T+|u| * X := by
    have h := abs_sub (u*X+v) (u*X)
    simpa [mag,bx] using h
  constructor
  · intro big
    constructor
    · by_contra! bad
      nlinarith [mul_pos (sub_pos.mpr bad) xpos]
    · by_contra! bad
      have p := mul_pos (sub_pos.mpr bad) (show 0 < X-1 by linarith)
      nlinarith [mul_nonneg (abs_nonneg u) (sub_nonneg.mpr hX)]
  · intro big
    constructor
    · nlinarith
    · nlinarith [mul_nonneg (sub_nonneg.mpr hX) ht]

/-- The number of distinct i occurring on any real line y=u*x+v for points
(x,y)=(10^g,(10^g-1)*10^i), g≥1. A witness g may be chosen separately for
each i; it need not range over a specified finite interval. -/
theorem at_most_four (s : Finset ℕ) (g : ℕ → ℕ) (u v : ℝ)
    (gpos : ∀ i ∈ s, 1 ≤ g i)
    (line : ∀ i ∈ s, ((10:ℝ)^(g i)-1)*10^i = u*10^(g i)+v) :
    s.card ≤ 4 := by
  classical
  let X := fun i => (10:ℝ)^(g i)
  have hX (i) (hi : i ∈ s) : 10 ≤ X i := by
    simpa [X] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (gpos i hi))
  let A := s.filter (fun i => 2*|v| ≤ |u| * X i)
  let B := s.filter (fun i => 2*|u| * X i ≤ |v|)
  let C := s.filter (fun i => |u| * X i < 2*|v| ∧ |v| < 2*|u| * X i)
  have ba (i) (hi : i ∈ A) : |u| ≤ 2*(10:ℝ)^i ∧ (10:ℝ)^i ≤ 2*|u| := by
    obtain ⟨hs,big⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := (bounds (X i) (10^i) u v (hX i hs) (by positivity) (line i hs)).1 big
    constructor <;> linarith [abs_nonneg u]
  have ca : A.card ≤ 1 := Finset.card_le_one.mpr
    (fun i hi j hj => rigid (ba i hi).1 (ba i hi).2 (ba j hj).1 (ba j hj).2)
  have bb (i) (hi : i ∈ B) : |v| ≤ 2*(10:ℝ)^(i+g i) ∧ (10:ℝ)^(i+g i) ≤ 2*|v| := by
    obtain ⟨hs,big⟩ := mem_filter.mp hi
    obtain ⟨l,r⟩ := (bounds (X i) (10^i) u v (hX i hs) (by positivity) (line i hs)).2 big
    rw [pow_add]
    change |v| ≤ 2*((10:ℝ)^i*X i) ∧ (10:ℝ)^i*X i ≤ 2*|v|
    constructor <;> linarith [abs_nonneg v]
  have bs (i) (hi : i ∈ B) (j) (hj : j ∈ B) : i+g i = j+g j :=
    rigid (bb i hi).1 (bb i hi).2 (bb j hj).1 (bb j hj).2
  have cb : B.card ≤ 2 := by
    by_contra! h
    obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
    let K := (10:ℝ)^(i+g i)
    have pos : 0 < K := by dsimp [K]; positivity
    have root (a) (ha : a ∈ B) : u*(X a)^2 + (v-K)*X a + K = 0 := by
      have H : K = (10:ℝ)^a*X a := by
        dsimp [K,X]
        rw [bs i hi a ha,pow_add]
      have p := line a (mem_filter.mp ha).1
      change (X a-1)*10^a = u*X a + v at p
      rw [H]
      linear_combination -(X a)*p
    rcases WordTriplePeriodic.quadratic_at_most_two u (v-K) K (X i) (X j) (X k)
      pos.ne' (root _ hi) (root _ hj) (root _ hk) with h | h | h
    · have := pow_inj h
      have := bs i hi j hj
      omega
    · have := pow_inj h
      have := bs j hj k hk
      omega
    · have := pow_inj h
      have := bs i hi k hk
      omega
  have bc (i) (hi : i ∈ C) : |v| / |u| ≤ 2*X i ∧ X i ≤ 2*(|v| / |u|) := by
    obtain ⟨hs,l,r⟩ := mem_filter.mp hi
    have up : 0 < |u| := by
      by_contra! hn
      have hu : |u|=0 := le_antisymm hn (abs_nonneg _)
      rw [hu] at r
      nlinarith [abs_nonneg v]
    constructor
    · apply (div_le_iff₀ up).mpr
      linarith
    · rw [←mul_div_assoc]
      apply (le_div_iff₀ up).mpr
      nlinarith
  have cc : C.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    have ge : g i = g j :=
      rigid (bc i hi).1 (bc i hi).2 (bc j hj).1 (bc j hj).2
    have he : X i = X j := by simp [X,ge]
    have p := line i (mem_filter.mp hi).1
    have q := line j (mem_filter.mp hj).1
    change (X i-1)*10^i = u*X i+v at p
    change (X j-1)*10^j = u*X j+v at q
    rw [←he] at q
    exact pow_inj (mul_left_cancel₀ (show X i-1 ≠ 0 by have := hX i (mem_filter.mp hi).1; linarith)
      (p.trans q.symm))
  have cover : s ⊆ A ∪ B ∪ C := by
    intro i hi
    by_cases la : 2*|v| ≤ |u| * X i
    · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hi,la⟩))
    by_cases lb : 2*|u| * X i ≤ |v|
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hi,lb⟩))
    exact mem_union_right _ (mem_filter.mpr ⟨hi,lt_of_not_ge la,lt_of_not_ge lb⟩)
  have h := (card_le_card cover).trans (card_union_le _ _)
  have h' := card_union_le A B
  omega

private theorem gapParity (A B C D P : ℤ) (hA : 2 ∣ A) (hB : 2 ∣ B)
    (hC : 2 ∣ C) (hD : 2 ∣ D) :
    ((P-1)*A-(P*C-1)*B)*(D-C) - ((P*C-1)*B-(P*D-1))*(C-1) ≠ 0 := by
  obtain ⟨a,rfl⟩ := hA
  obtain ⟨b,rfl⟩ := hB
  obtain ⟨c,rfl⟩ := hC
  obtain ⟨d,rfl⟩ := hD
  intro h
  ring_nf at h
  omega

private theorem even_pow (n : ℕ) (h : 0 < n) : (2:ℤ) ∣ 10^n := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_succ_of_ne_zero h.ne'
  exact ⟨5*(10:ℤ)^k,by rw [pow_succ]; ring⟩

private theorem lowest_last (i j k a b c : ℕ) (u v : ℝ)
    (hki : k < i) (hkj : k < j) (hab : a < b) (hac : a < c)
    (la : ((10:ℝ)^a-1)*10^i = u*10^a+v)
    (lb : ((10:ℝ)^b-1)*10^j = u*10^b+v)
    (lc : ((10:ℝ)^c-1)*10^k = u*10^c+v) : False := by
  let A : ℤ := 10^(i-k)
  let B : ℤ := 10^(j-k)
  let C : ℤ := 10^(b-a)
  let D : ℤ := 10^(c-a)
  let P : ℤ := 10^a
  let T : ℝ := 10^k
  have dec (m n : ℕ) (hle : m ≤ n) :
      (10:ℝ)^n = (10:ℝ)^m * ((10:ℤ)^(n-m):ℝ) := by
    push_cast
    rw [←pow_add, Nat.add_sub_of_le hle]
  have p : ((P:ℝ)-1)*(T*(A:ℝ)) = u*P+v := by
    simpa [P,T,A,dec k i hki.le] using la
  have q : ((P:ℝ)*(C:ℝ)-1)*(T*(B:ℝ)) = u*((P:ℝ)*(C:ℝ))+v := by
    simpa [P,T,B,C,dec a b hab.le,dec k j hkj.le] using lb
  have r : ((P:ℝ)*(D:ℝ)-1)*T = u*((P:ℝ)*(D:ℝ))+v := by
    simpa [P,T,D,dec a c hac.le] using lc
  have ht : T ≠ 0 := by dsimp [T]; positivity
  have z : ((P-1)*A-(P*C-1)*B)*(D-C)-((P*C-1)*B-(P*D-1))*(C-1) = 0 := by
    have realz : (((P:ℝ)-1)*A-(P*C-1:ℝ)*B)*(D-C:ℝ) -
        ((P*C-1:ℝ)*B-(P*D-1:ℝ))*(C-1:ℝ) = 0 := by
      apply (mul_eq_zero.mp (show T*_ = 0 from ?_)).resolve_left ht
      linear_combination ((D:ℝ)-C)*p + (1-(D:ℝ))*q + ((C:ℝ)-1)*r
    exact_mod_cast realz
  exact gapParity A B C D P (even_pow _ (by omega)) (even_pow _ (by omega))
    (even_pow _ (by omega)) (even_pow _ (by omega)) z

private theorem ordered (i j k a b c : ℕ) (u v : ℝ) (apos : 1 ≤ a)
    (hab : a < b) (hbc : b < c)
    (la : ((10:ℝ)^a-1)*10^i = u*10^a+v)
    (lb : ((10:ℝ)^b-1)*10^j = u*10^b+v)
    (lc : ((10:ℝ)^c-1)*10^k = u*10^c+v) : i = j ∨ j = k ∨ i = k := by
  let A : ℝ := 10^a
  let B : ℝ := 10^b
  let C : ℝ := 10^c
  let I : ℝ := 10^i
  let J : ℝ := 10^j
  let K : ℝ := 10^k
  let L := (C-B)*(A-1)
  let R := (B-A)*(C-1)
  change (A-1)*I = u*A+v at la
  change (B-1)*J = u*B+v at lb
  change (C-1)*K = u*C+v at lc
  have ha : 10 ≤ A := by
    simpa [A] using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) apos)
  have hb : 10*A ≤ B := scale_step hab
  have hc : 10*B ≤ C := scale_step hbc
  have lpos : 0 < L := mul_pos (by linarith) (by linarith)
  have rpos : 0 < R := mul_pos (by linarith) (by linarith)
  have lr : L < R := by
    change (C-B)*(A-1) < (B-A)*(C-1)
    rw [mul_comm (B-A)]
    calc (C-B)*(A-1) < (C-1)*(A-1) :=
             mul_lt_mul_of_pos_right (by linarith) (by linarith)
         _ ≤ (C-1)*(B-A) := mul_le_mul_of_nonneg_left (by linarith) (by linarith)
  have rel : L*(J-I) = R*(K-J) := by
    dsimp only [L,R]
    linear_combination -(C-B)*la + (C-A)*lb - (B-A)*lc
  by_cases eq : i=j
  · exact Or.inl eq
  by_cases eq2 : j=k
  · exact Or.inr (Or.inl eq2)
  have ip : 0 < I := by dsimp [I]; positivity
  have jp : 0 < J := by dsimp [J]; positivity
  have kp : 0 < K := by dsimp [K]; positivity
  by_cases h : i < j
  · have ij : 10*I ≤ J := scale_step h
    have delta : 0 < K-J := pos_of_mul_pos_right
      (rel ▸ mul_pos lpos (show 0 < J-I by linarith)) rpos.le
    have jk : j < k := by
      apply lt_of_not_ge
      intro nk
      have : K ≤ J := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) nk
      linarith
    have big : 10*J ≤ K := scale_step jk
    have cmp : L*(J-I) < R*(K-J) := by
      calc _ < R*(J-I) := mul_lt_mul_of_pos_right lr (by linarith)
           _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) rpos.le
    exact False.elim (cmp.ne rel)
  · have ji : 10*J ≤ I := scale_step (show j < i by omega)
    have neg : K < J := by
      apply lt_of_not_ge
      intro hn
      nlinarith [mul_neg_of_pos_of_neg lpos (show J-I < 0 by linarith),
        mul_nonneg rpos.le (sub_nonneg.mpr hn)]
    have kj : k < j := by
      apply lt_of_not_ge
      intro nk
      have : J ≤ K := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) nk
      linarith
    exact False.elim (lowest_last i j k a b c u v (by omega) kj hab (by omega) la lb lc)

/-- Sharp bound. Real order rules out increasing decimal values at three
increasing abscissae. A parity obstruction rules out the decreasing case. -/
theorem at_most_two (s : Finset ℕ) (g : ℕ → ℕ) (u v : ℝ)
    (gpos : ∀ i ∈ s, 1 ≤ g i)
    (line : ∀ i ∈ s, ((10:ℝ)^(g i)-1)*10^i = u*10^(g i)+v) :
    s.card ≤ 2 := by
  classical
  by_contra! h
  obtain ⟨i,j,k,hi,hj,hk,hij,hik,hjk⟩ := two_lt_card_iff.mp h
  have inj (r) (hr : r ∈ s) (t) (ht : t ∈ s) (hg : g r = g t) : r=t := by
    have a := line r hr
    have b := line t ht
    rw [←hg] at b
    have hp : 10 ≤ (10:ℝ)^(g r) := by
      simpa using (pow_le_pow_right₀ (by norm_num : (1:ℝ)≤10) (gpos r hr))
    exact pow_inj (mul_left_cancel₀ (show (10:ℝ)^(g r)-1 ≠ 0 by linarith) (a.trans b.symm))
  have ng1 : g i ≠ g j := fun e => hij (inj i hi j hj e)
  have ng2 : g i ≠ g k := fun e => hik (inj i hi k hk e)
  have ng3 : g j ≠ g k := fun e => hjk (inj j hj k hk e)
  have ord (x) (hx : x ∈ s) (y) (hy : y ∈ s) (z) (hz : z ∈ s)
      (h1 : g x < g y) (h2 : g y < g z) : x=y ∨ y=z ∨ x=z :=
    ordered x y z _ _ _ u v (gpos x hx) h1 h2 (line x hx) (line y hy) (line z hz)
  rcases (show (g i < g j ∧ g j < g k) ∨ (g i < g k ∧ g k < g j) ∨
    (g j < g i ∧ g i < g k) ∨ (g j < g k ∧ g k < g i) ∨
    (g k < g i ∧ g i < g j) ∨ (g k < g j ∧ g j < g i) by omega) with h|h|h|h|h|h
  · have := ord i hi j hj k hk h.1 h.2; tauto
  · have := ord i hi k hk j hj h.1 h.2; tauto
  · have := ord j hj i hi k hk h.1 h.2; tauto
  · have := ord j hj k hk i hi h.1 h.2; tauto
  · have := ord k hk i hi j hj h.1 h.2; tauto
  · have := ord k hk j hj i hi h.1 h.2; tauto

end DecimalBlocks.WordTripleLine
