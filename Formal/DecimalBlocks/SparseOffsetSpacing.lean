import Std

namespace DecimalBlocks.SparseOffsetSpacing

/-- For slope A/H and target z + p/q, the signed error after clearing Hq. -/
def rowError (A H q K z p : Int) : Int := q * A * K - H * (q * z + p)

/-- The later row and a rescaled earlier row cancel at their common high
place. Both the remaining multiplier and the phase numerator are signed. -/
theorem eliminate (A H q X c₁ c₂ b z₁ z₂ p₁ p₂ : Int) :
    rowError A H q (c₂ - b*c₁) (z₂ - b*z₁) (p₂ - b*p₁) =
      rowError A H q (b*X + c₂) z₂ p₂ - b*rowError A H q (X+c₁) z₁ p₁ := by
  simp only [rowError, Int.mul_sub, Int.mul_add, Int.mul_assoc, Int.mul_left_comm,
    Int.mul_comm]
  omega

/-- E₁,E₂ bound the two input errors in units of 1/H. The combined error in
the q-multiplied equation is bounded by q(E₂+bE₁), with both signs retained. -/
theorem combined_error (A H q X c₁ c₂ b z₁ z₂ p₁ p₂ E₁ E₂ : Int)
    (hb : 0 ≤ b)
    (h₁ : -(q*E₁) ≤ rowError A H q (X+c₁) z₁ p₁ ∧
      rowError A H q (X+c₁) z₁ p₁ ≤ q*E₁)
    (h₂ : -(q*E₂) ≤ rowError A H q (b*X+c₂) z₂ p₂ ∧
      rowError A H q (b*X+c₂) z₂ p₂ ≤ q*E₂) :
    -(q*(E₂+b*E₁)) ≤ rowError A H q (c₂-b*c₁) (z₂-b*z₁) (p₂-b*p₁) ∧
      rowError A H q (c₂-b*c₁) (z₂-b*z₁) (p₂-b*p₁) ≤ q*(E₂+b*E₁) := by
  rw [eliminate A H q X]
  have lower := Int.mul_le_mul_of_nonneg_left h₁.1 hb
  have upper := Int.mul_le_mul_of_nonneg_left h₁.2 hb
  rw [Int.mul_neg] at lower
  have budget : q*(E₂+b*E₁) = q*E₂+b*(q*E₁) := by
    simp only [Int.mul_add, Int.mul_left_comm]
  rw [budget]
  omega

/-- On the diagonal a combined error strictly less than one unit of the
integer target forces the two target phases to agree modulo q. -/
theorem diagonal_target (A H q X c₁ b z₁ z₂ p₁ p₂ E₁ E₂ : Int)
    (hb : 0 ≤ b) (hH : 0 < H) (small : q*(E₂+b*E₁) < H)
    (h₁ : -(q*E₁) ≤ rowError A H q (X+c₁) z₁ p₁ ∧
      rowError A H q (X+c₁) z₁ p₁ ≤ q*E₁)
    (h₂ : -(q*E₂) ≤ rowError A H q (b*X+b*c₁) z₂ p₂ ∧
      rowError A H q (b*X+b*c₁) z₂ p₂ ≤ q*E₂) :
    p₂-b*p₁ = q*(b*z₁-z₂) := by
  have bounds := combined_error A H q X c₁ (b*c₁) b z₁ z₂ p₁ p₂ E₁ E₂ hb h₁ h₂
  simp only [Int.sub_self, rowError, Int.mul_zero, Int.zero_sub] at bounds
  let Z := q*(z₂-b*z₁)+(p₂-b*p₁)
  have inside : -H < H*Z ∧ H*Z < H := by dsimp [Z]; omega
  have hn : Z = 0 := by
    by_cases hp : 1 ≤ Z
    · have h := Int.mul_le_mul_of_nonneg_left hp (Int.le_of_lt hH)
      rw [Int.mul_one] at h
      omega
    · by_cases hn : Z ≤ -1
      · have h := Int.mul_le_mul_of_nonneg_left hn (Int.le_of_lt hH)
        rw [Int.mul_neg_one] at h
        omega
      · omega
  dsimp [Z] at hn
  simp only [Int.mul_sub] at hn ⊢
  omega

/-- A scaled pair with one positive power correction per row is diagonal
exactly when the two correction exponents differ by the same lag. -/
theorem power_diagonal (B t j k d : Nat) (hB : 1 < B) :
    B^(t+d) + B^k = B^d * (B^t + B^j) ↔ k = j+d := by
  rw [Nat.pow_add' B t d, Nat.mul_add, ← Nat.pow_add' B j d]
  constructor
  · intro h
    have eq := Nat.add_left_cancel h
    by_cases hk : k < j+d
    · have := Nat.pow_lt_pow_of_lt hB hk
      omega
    · by_cases hk' : j+d < k
      · have := Nat.pow_lt_pow_of_lt hB hk'
        omega
      · omega
  · intro h
    rw [h]

/-- Two integer grid indices in a common half-open cell of width K differ
strictly by less than K, even when their common quotient is negative. -/
theorem common_cell_spacing (x y K : Int) (hK : 0 < K) (same : x / K = y / K) :
    -K < x - y ∧ x - y < K := by
  have hx := Int.emod_add_ediv x K
  have hy := Int.emod_add_ediv y K
  rw [same] at hx
  have hx₀ := Int.emod_nonneg x (Int.ne_of_gt hK)
  have hy₀ := Int.emod_nonneg y (Int.ne_of_gt hK)
  have hx₁ := Int.emod_lt_of_pos x hK
  have hy₁ := Int.emod_lt_of_pos y hK
  omega

private theorem count_or_zip (left right : List Bool) :
    (List.zipWith (· || ·) left right).count true ≤ left.count true + right.count true := by
  induction left generalizing right with
  | nil => simp
  | cons a tail ih =>
    cases right with
    | nil => simp
    | cons b rest =>
      have bound := ih rest
      cases a <;> cases b <;> simp [List.zipWith, List.count_cons] <;> omega

/-- The ith bit of zipWith or mask mask.tail tests precisely positions i and
i+1. Endpoints contribute to at most one window and interior bits to two. -/
theorem adjacent_window_mismatches (mask : List Bool) :
    (List.zipWith (· || ·) mask mask.tail).count true ≤ 2 * mask.count true := by
  have bound := count_or_zip mask mask.tail
  have fewer : mask.tail.count true ≤ mask.count true := by
    cases mask with
    | nil => simp
    | cons a rest => cases a <;> simp [List.count_cons]
  omega

end DecimalBlocks.SparseOffsetSpacing
