import Mathlib.Tactic
import Mathlib.Topology.Algebra.InfiniteSum.Real
import Mathlib.Algebra.Field.Subfield.Basic

/-!
A decimal letter splits into two small alphabets and the exceptional
letter 7. The identity is pointwise, hence also holds after taking
differences and finite linear combinations over any ring.
-/

namespace DecimalBlocks.DigitFilterBridge

abbrev Digit := Fin 10

def val (d : Digit) : ℤ := d.val
def hit (d : Digit) : ℤ := if d.val = 7 then 1 else 0
def lo (d : Digit) : ℤ := if d.val = 7 then 0 else (d.val % 3 : ℕ)
def hi (d : Digit) : ℤ := if d.val = 7 then 0 else (d.val / 3 : ℕ)

/-- The product over all decimal letters other than 7. -/
def test (x : ℤ) : ℤ :=
  x * (x-1) * (x-2) * (x-3) * (x-4) * (x-5) * (x-6) * (x-8) * (x-9)

theorem test_hit : ∀ d : Digit, test (val d) = 10080 * hit d := by decide
theorem test_zero : ∀ d : Digit, test (val d) = 0 ↔ d.val ≠ 7 := by decide
theorem decode : ∀ d : Digit, val d = lo d + 3 * hi d + 7 * hit d := by decide
theorem bounds : ∀ d : Digit, 0 ≤ lo d ∧ lo d ≤ 2 ∧ 0 ≤ hi d ∧ hi d ≤ 3 := by decide

/-- Form of the bridge retaining the polynomial itself, without division. -/
theorem residual : ∀ d : Digit,
    test (val d) = 1440 * (val d - lo d - 3 * hi d) := by decide

theorem diff_eq (a b : Digit) (ha : a.val ≠ 7) (hb : b.val ≠ 7)
    (hh : hi b = hi a) : val b - val a = lo b - lo a := by
  rw [decode b, decode a, hh]
  simp only [hit, if_neg ha, if_neg hb]
  ring

variable {R : Type*} [Ring R]

/-- The weights can include powers of 1/10 in the rational or real case. -/
theorem weighted_residual (I : Finset ℕ) (w : ℕ → R) (a : ℕ → Digit) :
    (∑ i ∈ I, w i * (test (val (a i)) : R)) =
      ∑ i ∈ I, w i * (1440 * ((val (a i) : R) - (lo (a i) : R) -
        3 * (hi (a i) : R))) := by
  simp only [residual, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]

/-- The hypotheses are needed only at the two endpoints of each observed pair.
The index set may be any finite subset of the window. -/
theorem weighted_diff (I : Finset ℕ) (w : ℕ → R) (a : ℕ → Digit) (p : ℕ)
    (free : ∀ i ∈ I, (a i).val ≠ 7 ∧ (a (i+p)).val ≠ 7)
    (periodic : ∀ i ∈ I, hi (a (i+p)) = hi (a i)) :
    (∑ i ∈ I, w i * ((val (a (i+p)) : R) - (val (a i) : R))) =
      ∑ i ∈ I, w i * ((lo (a (i+p)) : R) - (lo (a i) : R)) := by
  refine Finset.sum_congr rfl ?_
  intro i h
  rw [← Int.cast_sub, ← Int.cast_sub,
      diff_eq _ _ (free i h).1 (free i h).2 (periodic i h)]

/-- A discrepancy between the two filtered sums certifies an actual 7
somewhere in the tested pairs, provided the upper component repeats. -/
theorem witness_of_ne (I : Finset ℕ) (w : ℕ → R) (a : ℕ → Digit) (p : ℕ)
    (periodic : ∀ i ∈ I, hi (a (i+p)) = hi (a i))
    (hne : (∑ i ∈ I, w i * ((val (a (i+p)) : R) - (val (a i) : R))) ≠
      ∑ i ∈ I, w i * ((lo (a (i+p)) : R) - (lo (a i) : R))) :
    ∃ i ∈ I, (a i).val = 7 ∨ (a (i+p)).val = 7 := by
  by_contra h
  apply hne
  refine weighted_diff I w a p ?_ periodic
  intro i hi'
  exact ⟨fun e => h ⟨i, hi', Or.inl e⟩, fun e => h ⟨i, hi', Or.inr e⟩⟩

section TwoFilters

variable {K : Type*} [CommRing K]

/-- Apply two ordinary position filters. Their composition is convolution
of the weights, even though the decomposition used to build them is pointwise. -/
def twice (I J : Finset ℕ) (u v : ℕ → K) (x : ℕ → K) (s : ℕ) : K :=
  ∑ i ∈ I, u i * ∑ j ∈ J, v j * x (s+i+j)

theorem swap (I J : Finset ℕ) (u v : ℕ → K) (x : ℕ → K) (s : ℕ) :
    twice I J u v x s = twice J I v u x s := by
  unfold twice
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  rw [show s+i+j = s+j+i by omega]
  ring

theorem twice_zero (I J : Finset ℕ) (u v : ℕ → K) (x : ℕ → K) (s : ℕ)
    (h : ∀ i ∈ I, (∑ j ∈ J, v j * x (s+i+j)) = 0) :
    twice I J u v x s = 0 := by
  exact Finset.sum_eq_zero fun i hi' => by rw [h i hi', mul_zero]

theorem two_filter_bridge (I J : Finset ℕ) (u v : ℕ → K) (a : ℕ → Digit) (s : ℕ)
    (hl : ∀ i ∈ I, (∑ j ∈ J, v j * (lo (a (s+i+j)) : K)) = 0)
    (hh : ∀ j ∈ J, (∑ i ∈ I, u i * (hi (a (s+j+i)) : K)) = 0) :
    twice I J u v (fun n => (val (a n) : K)) s =
      7 * twice I J u v (fun n => (hit (a n) : K)) s := by
  have l := twice_zero I J u v (fun n => (lo (a n) : K)) s hl
  have h := twice_zero J I v u (fun n => (hi (a n) : K)) s hh
  rw [swap] at h
  calc
    _ = twice I J u v (fun n => (lo (a n) : K)) s +
        3 * twice I J u v (fun n => (hi (a n) : K)) s +
        7 * twice I J u v (fun n => (hit (a n) : K)) s := by
          unfold twice
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [decode]
          push_cast
          ring
    _ = _ := by rw [l, h]; ring

end TwoFilters

section Residues

/-- Two small tables read only the residues of the decimal letter. -/
def mod3Weight (i : ℕ) : ℤ :=
  match i % 3 with
  | 0 => 0
  | 1 => -5
  | _ => 5

def mod5Weight (i : ℕ) : ℤ :=
  match i % 5 with
  | 0 => 0
  | 1 => 6
  | 2 => -3
  | 3 => 3
  | _ => 9

theorem residue_decode : ∀ d : Digit,
    val d = mod3Weight d.val + mod5Weight d.val + 15 * hit d := by decide

theorem weighted_residue (I : Finset ℕ) (w : ℕ → R) (a : ℕ → Digit) :
    (∑ i ∈ I, w i * (val (a i) : R)) =
      (∑ i ∈ I, w i * (mod3Weight (a i).val : R)) +
      (∑ i ∈ I, w i * (mod5Weight (a i).val : R)) +
      ∑ i ∈ I, w i * (15 * (hit (a i) : R)) := by
  simp only [residue_decode, Int.cast_add, Int.cast_mul, Int.cast_ofNat,
    mul_add, Finset.sum_add_distrib]

theorem two_filter_residue {K : Type*} [CommRing K]
    (I J : Finset ℕ) (u v : ℕ → K) (a : ℕ → Digit) (s : ℕ)
    (h3 : ∀ i ∈ I, (∑ j ∈ J, v j * (mod3Weight (a (s+i+j)).val : K)) = 0)
    (h5 : ∀ j ∈ J, (∑ i ∈ I, u i * (mod5Weight (a (s+j+i)).val : K)) = 0) :
    twice I J u v (fun n => (val (a n) : K)) s =
      15 * twice I J u v (fun n => (hit (a n) : K)) s := by
  have l := twice_zero I J u v (fun n => (mod3Weight (a n).val : K)) s h3
  have h := twice_zero J I v u (fun n => (mod5Weight (a n).val : K)) s h5
  rw [swap] at h
  calc
    _ = twice I J u v (fun n => (mod3Weight (a n).val : K)) s +
        twice I J u v (fun n => (mod5Weight (a n).val : K)) s +
        15 * twice I J u v (fun n => (hit (a n) : K)) s := by
          unfold twice
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [residue_decode]
          push_cast
          ring
    _ = _ := by rw [l, h]; ring

end Residues

/-- At the decimal evaluation point, membership of both table values in K
and nonmembership of the original value force infinitely many actual sevens.
The arithmetic Mahler-field inputs are separate hypotheses. -/
theorem infinite_hits_of_table_values (a : ℕ → Digit) (K : Subfield ℝ)
    (x u v : ℝ)
    (hx : HasSum (fun i => (val (a i) : ℝ) / 10^(i+1)) x)
    (hu : HasSum (fun i => (mod3Weight (a i).val : ℝ) / 10^(i+1)) u)
    (hv : HasSum (fun i => (mod5Weight (a i).val : ℝ) / 10^(i+1)) v)
    (out : x ∉ K) (insideU : u ∈ K) (insideV : v ∈ K) :
    Set.Infinite {i | (a i).val = 7} := by
  classical
  by_contra hn
  have hf := Set.not_infinite.mp hn
  let e := fun i => ((15 * hit (a i) : ℤ) : ℝ) / 10^(i+1)
  have he : HasSum e (∑ i ∈ hf.toFinset, e i) := by
    apply hasSum_sum_of_ne_finset_zero
    intro i hi
    have h : (a i).val ≠ 7 := fun h => hi (hf.mem_toFinset.mpr h)
    simp [e, hit, h]
  have heK : (∑ i ∈ hf.toFinset, e i) ∈ K := by
    apply K.sum_mem
    intro i _
    exact K.div_mem (K.intCast_mem _) (K.pow_mem (by simpa using K.intCast_mem (10 : ℤ) : (10:ℝ) ∈ K) _)
  have hsum := (hu.add hv).add he
  have eqn : (fun i => (val (a i) : ℝ) / 10^(i+1)) =
      (fun i => (mod3Weight (a i).val : ℝ) / 10^(i+1) +
        (mod5Weight (a i).val : ℝ) / 10^(i+1) + e i) := by
    funext i
    simp only [residue_decode, Int.cast_add, add_div, e]
  rw [eqn] at hx
  apply out
  rw [hx.unique hsum]
  exact K.add_mem (K.add_mem insideU insideV) heK

end DecimalBlocks.DigitFilterBridge
