import DecimalBlocks.WordSumTriples

namespace DecimalBlocks.WordTripleFibres

open Finset WordSumPaths WordSumCore WordSumTriples
open scoped Pointwise
variable {G : Type*} [AddCommGroup G] [DecidableEq G]

/-- The one support consequence needed from uniqueness of three-term sums. -/
def ThreeSupport (F : Finset G) : Prop :=
  ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ∀ u ∈ F, ∀ v ∈ F, ∀ w ∈ F,
    a+b+c = u+v+w → a=u ∨ a=v ∨ a=w

/-- Actual prefix windows have the needed three-term support recovery when the
underlying eight-term sparse frequencies are separated. -/
theorem prefix_three_support {m n : ℕ} (x : ℝ)
    (sep : WordLibrarySparseTransfer.Separated x n m (4+4)) :
    ThreeSupport (windows x n (fun i : Fin m => i.val)) := by
  classical
  let J (i : Fin m) := i.val
  intro a ha b hb c hc u hu v hv w hw eq
  obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hb
  obtain ⟨c, _, rfl⟩ := Finset.mem_image.mp hc
  obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨v, _, rfl⟩ := Finset.mem_image.mp hv
  obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hw
  let P : Fin 4 → Fin m := ![a,b,c,u]
  let T : Fin 4 → Fin m := ![u,v,w,u]
  have e : (∑ i, WordLibrarySums.cell x n (P i).val) ≡
      (∑ i, WordLibrarySums.cell x n (T i).val) [ZMOD (10:ℤ)^n] := by
    have lifted := congrArg (fun t : ZMod (10^n) => t + word x n J u) eq
    have z : ((∑ i, WordLibrarySums.cell x n (P i).val : ℤ) : ZMod (10^n)) =
        ((∑ i, WordLibrarySums.cell x n (T i).val : ℤ) : ZMod (10^n)) := by
      simpa [P,T,word,J,Fin.sum_univ_four,add_assoc] using lifted
    simpa using (ZMod.intCast_eq_intCast_iff _ _ (10^n)).mp z
  have h := WordLibrarySparseTransfer.four_sum_unique sep P T e a
  have original : a=u ∨ a=v ∨ a=w := by
    by_contra! ne
    have missing (i : Fin 4) : T i ≠ a := by
      fin_cases i <;> first | exact ne.1.symm | exact ne.2.1.symm | exact ne.2.2.symm
    have zero : (∑ i, (if T i = a then 1 else 0 : ℤ)) = 0 := by simp [missing]
    have one : 1 ≤ ∑ i, (if P i = a then 1 else 0 : ℤ) := by
      calc
        1 = (if P 0 = a then 1 else 0 : ℤ) := by simp [P]
        _ ≤ _ := Finset.single_le_sum (f := fun i => (if P i = a then 1 else 0 : ℤ))
          (fun i _ => by by_cases eq : P i = a <;> simp [eq]) (Finset.mem_univ 0)
    omega
  rcases original with h|h|h <;> simp [h]

/-- Each outside word hits at most one anchored target in F+S. -/
theorem outside_degree (S F T : Finset G) (hSF : S ⊆ F)
    (supp : ThreeSupport F) (hT : T ⊆ F+S) (a : G) (ha : a ∉ F) :
    (neighbours (adjacent S) T a).card ≤ 1 := by
  apply Finset.card_le_one.mpr
  intro z hz z' hz'
  obtain ⟨hzT, hs⟩ := Finset.mem_filter.mp hz
  obtain ⟨hzT', ht⟩ := Finset.mem_filter.mp hz'
  obtain ⟨b, hb, u, hu, hbu⟩ := Finset.mem_add.mp (hT hzT)
  obtain ⟨c, hc, v, hv, hcv⟩ := Finset.mem_add.mp (hT hzT')
  have eq : (z-a)+c+v = (z'-a)+b+u := by
    rw [← hbu, ← hcv]; abel
  have rz : a+(z-a)=b+u := by rw [hbu]; abel
  rcases supp (z-a) (hSF hs) c hc v (hSF hv) (z'-a) (hSF ht) b hb u
    (hSF hu) eq with e|e|e
  · exact sub_left_inj.mp e
  · have au : a=u := add_right_cancel (by simpa only [e] using rz.trans (add_comm b u))
    exact (ha (au ▸ hSF hu)).elim
  · have ab : a=b := add_right_cancel (by simpa only [e] using rz)
    exact (ha (ab ▸ hb)).elim

private theorem inside_degree (S F : Finset G) (hSF : S ⊆ F)
    (supp : ThreeSupport F) (z : G) (hz : z ∈ F+S) :
    (revNeighbours (adjacent S) F z).card ≤ 2 := by
  obtain ⟨b, hb, u, hu, hbu⟩ := Finset.mem_add.mp hz
  have sub : revNeighbours (adjacent S) F z ⊆ {b,u} := by
    intro a ha
    obtain ⟨haF, hs⟩ := Finset.mem_filter.mp ha
    have eq : a+(z-a)+b=b+u+b := by rw [hbu]; abel
    rcases supp a haF (z-a) (hSF hs) b hb b hb u (hSF hu) b hb eq with e|e|e <;>
      simp [e]
  exact (Finset.card_le_card sub).trans (by
    have := Finset.card_insert_le b ({u} : Finset G)
    simpa using this)

/-- For all target subsets of F+S there are at most two incidences per target
from F, and at most one incidence per outside word in total. -/
theorem anchored_edge_bound (A S F T : Finset G) (hSF : S ⊆ F)
    (supp : ThreeSupport F) (hT : T ⊆ F+S) :
    ∑ z ∈ T, reps A S z ≤ (A \ F).card + 2*T.card := by
  classical
  have pt (z : G) (hz : z ∈ T) : reps A S z ≤ reps (A \ F) S z + 2 := by
    let R := adjacent S
    have diff : revNeighbours R (A \ F) z =
        revNeighbours R A z \ revNeighbours R F z := by
      ext a
      by_cases h : R a z <;> simp [revNeighbours, h]
    have card := Finset.card_le_card_sdiff_add_card
      (s := revNeighbours R A z) (t := revNeighbours R F z)
    rw [← diff] at card
    exact card.trans (Nat.add_le_add_left (inside_degree S F hSF supp z (hT hz)) _)
  have out : edgeCount (adjacent S) (A \ F) T ≤ (A \ F).card := by
    calc
      _ ≤ ∑ _a ∈ A \ F, 1 := by
        apply Finset.sum_le_sum
        intro a ha
        exact outside_degree S F T hSF supp hT a (Finset.mem_sdiff.mp ha).2
      _ = _ := by simp
  rw [edgeCount_columns] at out
  calc
    _ ≤ ∑ z ∈ T, (reps (A \ F) S z+2) := Finset.sum_le_sum pt
    _ = (∑ z ∈ T, reps (A \ F) S z) + T.card*2 := by simp [Finset.sum_add_distrib]
    _ ≤ _ := Nat.add_le_add (by simpa [reps] using out) (Nat.mul_comm _ _).le

/-- Even when all words in A participate, triple inputs whose target already
has an anchored representation have mass at most three per outside word. -/
theorem anchored_triple_mass (A S F : Finset G) (hSF : S ⊆ F)
    (supp : ThreeSupport F) :
    ∑ z ∈ (F+S).filter (fun z => 3 ≤ reps A S z), reps A S z ≤ 3*(A \ F).card := by
  apply WordLibrarySparseTransfer.inputs_with_three_representations
  exact fun T hT => anchored_edge_bound A S F T hSF supp hT

open WordLibrarySums

/-- Distance to some integer, keeping the witnessing integer explicit. -/
def Near (x : ℝ) (q : ℤ) (e : ℝ) : Prop := ∃ z : ℤ, |(q:ℝ)*x-z| ≤ e

private theorem near_sub {x u v} {a b : ℤ} (ha : Near x a u) (hb : Near x b v) :
    Near x (a-b) (u+v) := by
  obtain ⟨i,hi⟩ := ha
  obtain ⟨j,hj⟩ := hb
  refine ⟨i-j, ?_⟩
  push_cast
  rw [show ((a:ℝ)-b)*x-(i-j) = (a*x-i)-(b*x-j) by ring]
  exact (abs_sub _ _).trans (add_le_add hi hj)

private theorem near_mul_nat (k : ℕ) {x e : ℝ} {q : ℤ} (hit : Near x q e) :
    Near x ((k:ℤ)*q) (k*e) := by
  obtain ⟨z, hz⟩ := hit
  refine ⟨(k:ℤ)*z, ?_⟩
  push_cast
  rw [show (k:ℝ)*q*x-k*z = k*((q:ℝ)*x-z) by ring, abs_mul,
    abs_of_nonneg (Nat.cast_nonneg _)]
  exact mul_le_mul_of_nonneg_left hz (Nat.cast_nonneg _)

private theorem near_shift {x : ℝ} {q : ℤ} {n h t : ℕ} {c : ℝ}
    (ht : t≤h) (hn : Near x q (c/10^(n+h))) :
    Near x ((10:ℤ)^t*q) (c/10^n) := by
  obtain ⟨z, hz⟩ := hn
  refine ⟨(10:ℤ)^t*z, ?_⟩
  push_cast
  rw [show (10:ℝ)^t*q*x-10^t*z = 10^t*((q:ℝ)*x-z) by ring, abs_mul,
    abs_of_nonneg (by positivity : 0≤(10:ℝ)^t)]
  have rates : (10:ℝ)^t ≤ 10^h := pow_le_pow_right₀ (by norm_num) ht
  calc
    _ ≤ (10:ℝ)^h*(c/10^(n+h)) :=
      mul_le_mul rates hz (abs_nonneg _) (by positivity)
    _ = _ := by rw [pow_add]; field_simp; ring

private theorem near_of_long_hit (x : ℝ) (N a b c : ℕ)
    (hit : cell x N c ≡ cell x N a + cell x N b [ZMOD (10:ℤ)^N]) :
    Near x ((10:ℤ)^a+10^b-10^c) (27/10^N) := by
  let J : Fin 3 → ℕ := ![a,b,c]
  let f : Fin 3 → ℤ := ![1,1,-1]
  have low (i : Fin 3) : |f i| ≤ 9 := by fin_cases i <;> norm_num [f]
  have dvd : (10 : ℤ)^N ∣ ∑ i, f i * cell x N (J i) := by
    simpa [f, J, Fin.sum_univ_three, sub_eq_add_neg, add_assoc] using Int.modEq_iff_dvd.mp hit
  simpa [Near, J, f, Fin.sum_univ_three, sub_eq_add_neg, add_assoc, show (9:ℝ)*3=27 by norm_num] using
    sparse_approx x N J f low dvd

private theorem near_of_same (x : ℝ) (n a b : ℕ)
    (eq : cell x n b ≡ cell x n a [ZMOD (10:ℤ)^n]) :
    Near x ((10:ℤ)^a-10^b) (18/10^n) := by
  let J : Fin 2 → ℕ := ![a,b]
  let f : Fin 2 → ℤ := ![1,-1]
  have low (i : Fin 2) : |f i| ≤ 9 := by fin_cases i <;> norm_num [f]
  have dvd : (10:ℤ)^n ∣ ∑ i, f i * cell x n (J i) := by
    simpa [f, J, Fin.sum_univ_two, sub_eq_add_neg] using Int.modEq_iff_dvd.mp eq
  simpa [Near, f, J, Fin.sum_univ_two, sub_eq_add_neg, show (9:ℝ)*2=18 by norm_num] using sparse_approx x n J f low dvd

private theorem norm_separate {n M Q : ℕ} {q : ℤ}
    (Qpos : 0<Q) (fit : 576*Q^2*10^M<10^n)
    (small : |q| ≤ 2*(10:ℤ)^M)
    (near : Near (Real.sqrt 2) ((Q:ℤ)*q) (72*Q/10^n)) : q=0 := by
  by_contra hn
  obtain ⟨z, hz⟩ := near
  have Qint : (Q:ℤ)≠0 := by exact_mod_cast Qpos.ne'
  have g := PrimeStrideMoments.sqrt_two_gap (-z) ((Q:ℤ)*q) (mul_ne_zero Qint hn)
  rw [Int.cast_neg, neg_add_eq_sub, mul_comm (Real.sqrt 2) _] at g
  have qs : |(q:ℝ)| ≤ 2*(10:ℝ)^M := by exact_mod_cast small
  have fit' : 576*(Q:ℝ)^2*10^M < 10^n := by exact_mod_cast fit
  have qs' : 4*|(((Q:ℤ)*q:ℤ):ℝ)| ≤ 8*Q*(10:ℝ)^M := by
    push_cast
    rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
    nlinarith [mul_le_mul_of_nonneg_left qs (Nat.cast_nonneg Q : (0:ℝ)≤Q)]
  have lower : 1 ≤ (8*Q*(10:ℝ)^M)*(72*Q/10^n) := g.trans
    (mul_le_mul qs' hz (abs_nonneg _) (by positivity))
  rw [← mul_div_assoc, le_div_iff₀ (by positivity : (0:ℝ)<10^n)] at lower
  nlinarith

private theorem gap_injective {a b c d : ℕ} (ab : a<b) (cd : c<d)
    (eq : (10:ℤ)^b-10^a = 10^d-10^c) : a=c ∧ b=d := by
  have ord (a b c d : ℕ) (cd : c<d) (bd : b<d) :
      (10:ℤ)^b-10^a < 10^d-10^c := by
    have h1 : (10:ℤ)^(b+1) ≤ 10^d := pow_le_pow_right₀ (by norm_num) bd
    have h2 : (10:ℤ)^(c+1) ≤ 10^d := pow_le_pow_right₀ (by norm_num) cd
    rw [pow_succ] at h1 h2
    have hp : (0:ℤ)<10^d := by positivity
    have ha : (0:ℤ)<10^a := by positivity
    omega
  have bd : b=d := by
    rcases lt_trichotomy b d with hl|he|hg
    · exact ((ord a b c d cd hl).ne eq).elim
    · exact he
    · exact ((ord c d a b ab hg).ne eq.symm).elim
  subst d
  have ac : (10:ℤ)^a=10^c := by omega
  exact ⟨(pow_right_injective₀ (by norm_num : (0:ℤ)<10) (by norm_num : (10:ℤ)≠1)) ac, rfl⟩

/-- Crops of two realized long differences can coincide only when the
two directed early endpoint pairs coincide. Both late positions are arbitrary. -/
theorem equal_crop_recovers_endpoints {Q n h M i j I i' j' I' t u : ℕ}
    (Qpos : 0<Q) (fit : 576*Q^2*10^M<10^n) (ij : i<j) (ij' : i'<j') (ht : t≤h) (hu : u≤h)
    (bt : j+t≤M) (bu : j'+u≤M)
    (hit : Near (Real.sqrt 2) ((Q:ℤ)*(10^I+10^j-10^i)) (27*Q/10^(n+h)))
    (hit' : Near (Real.sqrt 2) ((Q:ℤ)*(10^I'+10^j'-10^i')) (27*Q/10^(n+h)))
    (same : cell (Real.sqrt 2) n (I'+u) ≡ cell (Real.sqrt 2) n (I+t)
      [ZMOD (10:ℤ)^n]) : i+t=i'+u ∧ j+t=j'+u := by
  have h1 := near_shift ht hit
  have h2 := near_shift hu hit'
  have h3 := near_mul_nat Q (near_of_same _ _ _ _ same)
  have hz := near_sub (near_sub h1 h2) h3
  let q : ℤ := (10:ℤ)^(j+t)-10^(i+t)-(10^(j'+u)-10^(i'+u))
  have hq : Near (Real.sqrt 2) ((Q:ℤ)*q) (72*Q/10^n) := by
    convert hz using 1
    · dsimp [q]; simp only [pow_add]; ring
    · field_simp; ring
  have hi : (10:ℤ)^(i+t) ≤ 10^(j+t) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hi' : (10:ℤ)^(i'+u) ≤ 10^(j'+u) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hj : (10:ℤ)^(j+t) ≤ 10^M := pow_le_pow_right₀ (by norm_num) bt
  have hj' : (10:ℤ)^(j'+u) ≤ 10^M := pow_le_pow_right₀ (by norm_num) bu
  have qsz : |q| ≤ 2*(10:ℤ)^M := by
    dsimp [q]
    rw [abs_le]
    have hp : 0 ≤ (10:ℤ)^(i+t) := by positivity
    have hp' : 0 ≤ (10:ℤ)^(i'+u) := by positivity
    omega
  exact gap_injective (by omega) (by omega) (sub_eq_zero.mp (norm_separate Qpos fit qsz hq))

/-- Each distinct realized lag contributes h+1 distinct members of the full
short-word library, even when every lag has its own early anchor and late hit. -/
theorem complexity_of_grid_near_hits (Q n h M : ℕ) (D : Finset ℕ) (start partner : ℕ → ℕ)
    (Qpos : 0<Q) (fit : 576*Q^2*10^M<10^n) (pos : ∀ d ∈ D, 0<d)
    (early : ∀ d ∈ D, start d+d+h≤M)
    (hit : ∀ d ∈ D, Near (Real.sqrt 2) ((Q:ℤ)*(10^(partner d)+10^(start d+d)-10^(start d)))
      (27*Q/10^(n+h))) :
    D.card*(h+1) ≤ (fullLibrary (Real.sqrt 2) n).card := by
  classical
  let val (p : ℕ×ℕ) : ZMod (10^n) := cell (Real.sqrt 2) n (partner p.1+p.2)
  have incl (p) (_ : p ∈ D.product (range (h+1))) : val p ∈ fullLibrary (Real.sqrt 2) n :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩
  have bound := Finset.card_le_card_of_injOn val incl (by
    rintro ⟨d,t⟩ hd ⟨e,u⟩ he eq
    obtain ⟨hd,ht⟩ := Finset.mem_product.mp hd
    obtain ⟨he,hu⟩ := Finset.mem_product.mp he
    have dt := pos d hd
    have et := pos e he
    have dm := early d hd
    have em := early e he
    replace ht := Finset.mem_range.mp ht
    replace hu := Finset.mem_range.mp hu
    have r := equal_crop_recovers_endpoints Qpos fit (by omega) (by omega)
      (show t≤h by omega) (show u≤h by omega) (by omega) (by omega) (hit d hd) (hit e he)
      (by simpa using (ZMod.intCast_eq_intCast_iff _ _ (10^n)).mp eq.symm)
    have de : d=e := by omega
    subst e
    have tu : t=u := by omega
    subst u
    rfl)
  simpa using bound

/-- At a fixed precision, each witnessed ordered early pair accounts for a
different word, even if separate witnesses were chosen for every pair. -/
theorem early_pairs_card (Q n M : ℕ) (E : Finset (ℕ × ℕ)) (partner : ℕ × ℕ → ℕ)
    (Qpos : 0<Q) (fit : 576*Q^2*10^M<10^n)
    (early : ∀ p ∈ E, p.1<p.2 ∧ p.2≤M)
    (hit : ∀ p ∈ E, Near (Real.sqrt 2)
      ((Q:ℤ)*(10^(partner p)+10^p.2-10^p.1)) (27*Q/10^n)) :
    E.card ≤ (fullLibrary (Real.sqrt 2) n).card := by
  classical
  let label (p : ℕ×ℕ) : ZMod (10^n) := cell (Real.sqrt 2) n (partner p)
  apply Finset.card_le_card_of_injOn label
  · intro p _
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨_, rfl⟩⟩
  · intro p hp q hq eq
    have h := equal_crop_recovers_endpoints (n:=n) (t:=0) (u:=0) (h:=0) Qpos fit
      (early p hp).1 (early q hq).1 (Nat.le_refl 0) (Nat.le_refl 0)
      (early p hp).2 (early q hq).2 (hit p hp) (hit q hq)
      (by simpa using (ZMod.intCast_eq_intCast_iff _ _ (10^n)).mp eq.symm)
    exact Prod.ext h.1 h.2

/-- Single-center specialization of the rational-grid theorem. -/
theorem complexity_of_near_hits (n h M : ℕ) (D : Finset ℕ) (start partner : ℕ → ℕ)
    (fit : 576*10^M<10^n) (pos : ∀ d ∈ D, 0<d)
    (early : ∀ d ∈ D, start d+d+h≤M)
    (hit : ∀ d ∈ D, Near (Real.sqrt 2) ((10:ℤ)^(partner d)+10^(start d+d)-10^(start d))
      (27/10^(n+h))) :
    D.card*(h+1) ≤ (fullLibrary (Real.sqrt 2) n).card := by
  apply complexity_of_grid_near_hits 1 n h M D start partner (by decide) (by simpa using fit)
    pos early
  simpa using hit

/-- Exact realization of the long difference word implies the near-hit premise. -/
theorem complexity_of_difference_hits (n h M : ℕ) (D : Finset ℕ) (start partner : ℕ → ℕ)
    (fit : 576*10^M<10^n) (pos : ∀ d ∈ D, 0<d)
    (early : ∀ d ∈ D, start d+d+h≤M)
    (hit : ∀ d ∈ D, cell (Real.sqrt 2) (n+h) (start d) ≡
      cell (Real.sqrt 2) (n+h) (partner d) + cell (Real.sqrt 2) (n+h) (start d+d)
      [ZMOD (10:ℤ)^(n+h)]) :
    D.card*(h+1) ≤ (fullLibrary (Real.sqrt 2) n).card :=
  complexity_of_near_hits n h M D start partner fit pos early fun d hd =>
    near_of_long_hit _ _ _ _ _ (hit d hd)

end DecimalBlocks.WordTripleFibres
