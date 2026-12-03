import DecimalBlocks.LocalNormSeparation
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Int.CardIntervalMod

namespace DecimalBlocks.PrivatePrimeGraphs

/-- Distinct private prime powers are pairwise relatively prime, so their
simultaneous occurrence in one repunit product consumes the product of all powers. -/
private theorem coprime_product_dvd {R : Type*} [DecidableEq R] (rows : Finset R)
    (m : R → ℕ) (P : ℕ)
    (rel : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → (m i).Coprime (m j))
    (each : ∀ i ∈ rows, m i ∣ P) : (∏ i ∈ rows, m i) ∣ P := by
  induction rows using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    have pair : (m a).Coprime (∏ i ∈ t, m i) := Nat.coprime_prod_right_iff.mpr
      (fun j hj => rel a (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by intro e; exact ha (e ▸ hj)))
    apply pair.mul_dvd_of_dvd_of_dvd (each a (Finset.mem_insert_self _ _))
    exact ih
      (fun i hi j hj hij => rel i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)
      (fun i hi => each i (Finset.mem_insert_of_mem hi))

/-- Finite cost of all rows whose private prime power has short period for 10^q.
The order bound can be witnessed by any exponent j+1 ≤ T. -/
theorem short_order_count {R : Type*} [DecidableEq R] (rows : Finset R)
    (m : R → ℕ) (J q T : ℕ) (hq : 0 < q)
    (rel : ∀ i ∈ rows, ∀ j ∈ rows, i ≠ j → (m i).Coprime (m j))
    (size : ∀ i ∈ rows, 10^J ≤ m i)
    (order : ∀ i ∈ rows, ∃ j < T, m i ∣ 10^(q*(j+1))-1) :
    J*rows.card ≤ q*T^2 := by
  let f := fun j : ℕ => 10^(q*(j+1))-1
  have dvd := coprime_product_dvd rows m (∏ j ∈ Finset.range T, f j) rel (by
    intro i hi
    obtain ⟨j,hj,hdiv⟩ := order i hi
    exact hdiv.trans (Finset.dvd_prod_of_mem f (Finset.mem_range.mpr hj)))
  have positive : 0 < ∏ j ∈ Finset.range T, f j := Finset.prod_pos fun j _ => by
    dsimp [f]
    have exp : 0 < q*(j+1) := by positivity
    have := Nat.one_lt_pow exp.ne' (by decide : 1 < 10)
    omega
  have low : 10^(J*rows.card) ≤ ∏ i ∈ rows, m i := by
    simpa [pow_mul] using (Finset.prod_le_prod' size)
  have upper : (∏ j ∈ Finset.range T, f j) ≤ (10^(q*T))^T := by
    calc _ ≤ ∏ _j ∈ Finset.range T, 10^(q*T) := Finset.prod_le_prod' fun j hj => by
           dsimp [f]
           apply (Nat.sub_le _ _).trans
           exact Nat.pow_le_pow_right (by decide)
             (Nat.mul_le_mul_left q (Finset.mem_range.mp hj))
         _ = _ := by simp
  apply (Nat.pow_le_pow_iff_right (by decide : 1<10)).mp
  calc 10^(J*rows.card) ≤ _ := low.trans ((Nat.le_of_dvd positive dvd).trans upper)
       _ = 10^(q*T^2) := by rw [← pow_mul]; congr 1; ring

/-- Norms detect coincidences in a box of 2,5,1+sqrt(2),10^q-1 after
evaluation at the actual root s modulo the full prime power. -/
theorem norm_dvd_of_evaluation {m s a b : ℤ} (root : m ∣ s^2-2)
    (evaluation : m ∣ a+b*s) : m ∣ a^2-2*b^2 := by
  have eq : a^2-2*b^2 = (a+b*s)*(a-b*s)+(s^2-2)*b^2 := by ring
  rw [eq]
  exact dvd_add (dvd_mul_of_dvd_left evaluation _) (dvd_mul_of_dvd_left root _)

/-- Explicit labels avoiding every zero norm on all cross-edges at one split prime. -/
theorem bipartite_split {R : Type*} [CommRing R] (s x y c : R) (root : s^2=2) :
    ((c-s*y)-(c+s*x))^2-2*(y-x)^2 = 8*x*y := by
  linear_combination (x+y)^2 * root

/-- A new prime larger than the number of previously kept rows always has
an affine residue class avoiding all their projective slopes. -/
theorem new_residue {R F : Type*} [Field F] [Fintype F] (rows : Finset R)
    (p Q : R → F) (few : rows.card < Fintype.card F)
    (reduced : ∀ i ∈ rows, Q i=0 → p i≠0) :
    ∃ a : F, ∀ i ∈ rows, p i ≠ a*Q i := by
  classical
  let bad := rows.image fun i => p i / Q i
  have proper : bad ≠ Finset.univ := (Finset.card_lt_iff_ne_univ bad).mp
    (Finset.card_image_le.trans_lt few)
  obtain ⟨a,ha⟩ : ∃ a : F, a ∉ bad := by
    by_contra! all
    exact proper (Finset.eq_univ_of_forall all)
  refine ⟨a,fun i hi eq => ?_⟩
  by_cases hz : Q i = 0
  · exact reduced i hi hz (by simpa [hz] using eq)
  · apply ha
    apply Finset.mem_image.mpr
    exact ⟨i, hi, (div_eq_iff hz).mpr eq⟩

/-- New splitting primes admit a permanent translate simultaneously avoiding
both square-root directions for every earlier fully reduced observation. -/
theorem two_new_residues {R F : Type*} [Field F] [Fintype F] (rows : Finset R)
    (p Q : R → F) (s : F) (few : 2*rows.card < Fintype.card F)
    (reduced : ∀ i ∈ rows, Q i=0 → p i≠0) :
    ∃ u : F, ∀ i ∈ rows, p i ≠ (u+s)*Q i ∧ p i ≠ (u-s)*Q i := by
  classical
  let left := rows.image fun i => p i/Q i - s
  let right := rows.image fun i => p i/Q i + s
  have h₁ : left.card ≤ rows.card := Finset.card_image_le
  have h₂ : right.card ≤ rows.card := Finset.card_image_le
  have proper : left ∪ right ≠ Finset.univ := (Finset.card_lt_iff_ne_univ _).mp
    ((Finset.card_union_le _ _).trans_lt (by omega))
  obtain ⟨u,hu⟩ : ∃ u : F, u ∉ left ∪ right := by
    by_contra! all
    exact proper (Finset.eq_univ_of_forall all)
  refine ⟨u, fun i hi => ?_⟩
  by_cases hz : Q i = 0
  · simpa [hz] using And.intro (reduced i hi hz) (reduced i hi hz)
  constructor
  · intro bad
    have eq := (div_eq_iff hz).mpr bad
    apply hu
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i,hi,by rw [eq]; ring⟩)
  · intro bad
    have eq := (div_eq_iff hz).mpr bad
    apply hu
    exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨i,hi,by rw [eq]; ring⟩)

/-- Conditioning on all digits except one free block leaves at most one
residue of this block for any fixed simultaneous congruence. -/
theorem free_block_residue {A h u v m target : ℕ} (unit : m.Coprime h)
    (hit₁ : Nat.ModEq m (A+h*u) target) (hit₂ : Nat.ModEq m (A+h*v) target) :
    Nat.ModEq m u v := Nat.ModEq.cancel_left_of_coprime unit
      (Nat.ModEq.add_left_cancel' A (hit₁.trans hit₂.symm))

/-- In a free decimal interval, the absolute count error for one CRT class
is at most one, uniformly in the product modulus and in the prior prefix. -/
theorem interval_residue_error (X m v : ℕ) (hm : 0 < m) :
    |((X.count (fun n => Nat.ModEq m n v) : ℕ) : ℝ) - (X : ℝ)/m| ≤ 1 := by
  have mpos : (0:ℝ) < m := by exact_mod_cast hm
  have hsum : (m:ℝ)*(X/m : ℕ) + (X%m : ℕ) = X := by
    exact_mod_cast Nat.div_add_mod X m
  have hrem : ((X%m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt X hm
  have hl : ((X/m : ℕ) : ℝ) ≤ (X:ℝ)/m := by
    apply (le_div_iff₀ mpos).mpr
    nlinarith only [hsum, (show (0:ℝ) ≤ (X%m : ℕ) by positivity)]
  have hh : (X:ℝ)/m ≤ ((X/m : ℕ) : ℝ) + 1 := by
    apply (div_le_iff₀ mpos).mpr
    nlinarith only [hsum, hrem]
  rw [Nat.count_modEq_card X hm v]
  split_ifs <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith

/-- Alternating binomial truncation on an outcome with n+1 forbidden primes. -/
theorem alternating_prefix (n J : ℕ) :
    (∑ j ∈ Finset.range (J+1), (-1:ℤ)^j*(n+1).choose j) =
        (-1:ℤ)^J*n.choose J := by
  induction J with
  | zero => simp
  | succ j ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, pow_succ]
    push_cast
    ring

/-- The odd Bonferroni truncation is a pointwise lower bound for the
indicator that none of the forbidden congruences occurs. -/
theorem bonferroni_odd (n b : ℕ) :
    (∑ j ∈ Finset.range (2*b+1+1), (-1:ℤ)^j*n.choose j) ≤
        if n=0 then 1 else 0 := by
  cases n with
  | zero =>
    rw [Finset.sum_range_succ']
    simp
  | succ n =>
    rw [alternating_prefix]
    simp [pow_succ, pow_mul, mul_comm 2 b]

end DecimalBlocks.PrivatePrimeGraphs
