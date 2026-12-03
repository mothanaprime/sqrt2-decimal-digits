import Std

namespace DecimalBlocks.WindowArithmetic

def Forces (d w m : Nat) : Prop :=
  m*w/1000 = (m*(w+1)-1)/1000 ∧ m*w/1000%10 = d

abbrev Ranges := List (Nat × Nat)

def inside (rs : Ranges) (t : Nat) : Bool :=
  rs.any fun (a,b) => decide (a ≤ t ∧ t ≤ b)

def checkCover (r0 : Ranges) (d M a : Nat) : List (Nat × Nat) → Bool
  | [] => a == 10000
  | (b,m) :: rest =>
    (if m == 0 then r0.any fun (l,r) => decide (l ≤ a ∧ b ≤ r+1)
     else decide (m ≤ M ∧ m*a/1000 = (m*b-1)/1000 ∧ m*a/1000%10 = d)) &&
    checkCover r0 d M b rest

theorem cover_sound {r0 : Ranges} {d M a t : Nat} (table : List (Nat × Nat))
    (ok : checkCover r0 d M a table = true) (ha : a ≤ t) (ht : t<10000) :
    inside r0 t = true ∨ ∃ m, 1 ≤ m ∧ m ≤ M ∧ Forces d t m := by
  induction table generalizing a with
  | nil => simp [checkCover] at ok; omega
  | cons pair rest ih =>
    obtain ⟨b,m⟩ := pair
    simp only [checkCover, Bool.and_eq_true] at ok
    by_cases hb : t < b
    · by_cases hm : m=0
      · subst m
        have h := ok.1
        simp only [beq_self_eq_true, if_true] at h
        obtain ⟨⟨u,v⟩, huv, huv'⟩ := List.any_eq_true.mp h
        simp only [decide_eq_true_eq] at huv'
        exact Or.inl (List.any_eq_true.mpr ⟨(u,v), huv, by simp; omega⟩)
      · have h := ok.1
        simp [hm] at h
        obtain ⟨hmax, hspan, hdigit⟩ := h
        have hlow := Nat.mul_le_mul_left m ha
        have hhigh := Nat.mul_le_mul_left m (show t+1 ≤ b by omega)
        have hmid : m*t ≤ m*(t+1)-1 := by rw [Nat.mul_succ]; omega
        refine Or.inr ⟨m, by omega, hmax, ?_⟩
        unfold Forces
        omega
    · exact ih ok.2 (by omega)

end DecimalBlocks.WindowArithmetic
