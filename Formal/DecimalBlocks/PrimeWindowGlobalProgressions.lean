import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowGlobalProgressions

open Finset

/-- A signed decimal expansion with every digit strictly between -10 and
10 can vanish only when all its digits vanish. -/
theorem no_carry {K : ℕ} (f : ℕ → ℤ)
    (small : ∀ n < K, |f n| < 10)
    (zero : ∑ n ∈ range K, f n*(10:ℤ)^n = 0) : ∀ n < K, f n = 0 := by
  induction K generalizing f with
  | zero => omega
  | succ K ih =>
    have split : (∑ n ∈ range (K+1), f n*(10:ℤ)^n) =
        10*(∑ n ∈ range K, f (n+1)*(10:ℤ)^n)+f 0 := by
      rw [sum_range_succ', mul_sum]
      simp only [pow_succ, pow_zero, mul_one]
      congr 1
      apply sum_congr rfl
      intro n _
      ring
    rw [split] at zero
    have bound := abs_lt.mp (small 0 (Nat.zero_lt_succ _))
    have head : f 0=0 := by omega
    have tail : (∑ n ∈ range K, f (n+1)*(10:ℤ)^n)=0 := by omega
    rintro (_ | n) hn
    · exact head
    · exact ih (fun t => f (t+1)) (fun j hj => small _ (by omega)) tail n (by omega)

private def spike (j n : ℕ) : ℤ := if n=j then 1 else 0

/-- Coefficient in (T^E-h T^i)(T^E-T^i), including its sign. -/
def rowDigit (E i : ℕ) (h : ℤ) (n : ℕ) : ℤ :=
  spike (2*E) n - (1+h)*spike (E+i) n + h*spike (2*i) n

theorem row_bound {E i n : ℕ} {h : ℤ} (cut : h=0 ∨ h=1) :
    |rowDigit E i h n| ≤ 2 := by
  rcases cut with rfl | rfl <;> unfold rowDigit spike <;> split_ifs <;> norm_num

theorem evaluate_row {E i K : ℕ} (hi : i<E) (length : 2*E<K) (h : ℤ) :
    ∑ n ∈ range K, rowDigit E i h n*(10:ℤ)^n =
      (10^E-h*10^i)*(10^E-10^i) := by
  have pick (j : ℕ) (hj : j<K) :
      (∑ n ∈ range K, spike j n*(10:ℤ)^n)=10^j := by
    simp [spike, ite_mul, hj]
  calc
    _ = (∑ n ∈ range K, spike (2*E) n*(10:ℤ)^n) -
        (1+h)*(∑ n ∈ range K, spike (E+i) n*(10:ℤ)^n) +
        h*(∑ n ∈ range K, spike (2*i) n*(10:ℤ)^n) := by
          rw [mul_sum, mul_sum, ←sum_sub_distrib, ←sum_add_distrib]
          apply sum_congr rfl
          intro n _
          unfold rowDigit
          ring
    _ = _ := by
      rw [pick _ length, pick _ (by omega), pick _ (by omega), show 2*E=E+E by omega,
        show 2*i=i+i by omega, pow_add, pow_add, pow_add]
      ring

/-- The exact truncated moment forces every coefficient of the combined
three-row polynomial to vanish, by the uniform digit bound eight. -/
theorem digits_of_moment {E F G i j l : ℕ} {h₁ h₂ h₃ a b c : ℤ}
    (iE : i<E) (jF : j<F) (lG : l<G)
    (cut₁ : h₁=0 ∨ h₁=1) (cut₂ : h₂=0 ∨ h₂=1) (cut₃ : h₃=0 ∨ h₃=1)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=2 ∨ c= -2)
    (moment : a*((10^E-h₁*10^i)*(10^E-10^i))+
      b*((10^F-h₂*10^j)*(10^F-10^j))+c*((10^G-h₃*10^l)*(10^G-10^l))=0) (p : ℕ) :
    a*rowDigit E i h₁ p+b*rowDigit F j h₂ p+c*rowDigit G l h₃ p=0 := by
  let K := 2*E+2*F+2*G+p+1
  let f n := a*rowDigit E i h₁ n+b*rowDigit F j h₂ n+c*rowDigit G l h₃ n
  have small (n : ℕ) (_ : n<K) : |f n|<10 := by
    have x := abs_le.mp (row_bound (E:=E) (i:=i) (n:=n) cut₁)
    have y := abs_le.mp (row_bound (E:=F) (i:=j) (n:=n) cut₂)
    have z := abs_le.mp (row_bound (E:=G) (i:=l) (n:=n) cut₃)
    dsimp [f]
    rw [abs_lt]
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> rcases hc with rfl | rfl <;>
      constructor <;> omega
  have ev : (∑ n ∈ range K, f n*(10:ℤ)^n)=0 := by
    rw [←evaluate_row iE (K:=K) (by dsimp [K]; omega),
      ←evaluate_row jF (K:=K) (by dsimp [K]; omega),
      ←evaluate_row lG (K:=K) (by dsimp [K]; omega),
      mul_sum, mul_sum, mul_sum, ←sum_add_distrib, ←sum_add_distrib] at moment
    convert moment using 1
    apply sum_congr rfl
    intro n _
    dsimp [f]
    ring
  exact no_carry f small ev p (by dsimp [K]; omega)

/-- Above the first mixed term only the leading digit can contribute. -/
theorem leading_digit {E i n : ℕ} (hi : i<E) (above : E+i<n) (h : ℤ) :
    rowDigit E i h n = if n=2*E then 1 else 0 := by
  simp [rowDigit, spike, show n≠E+i by omega, show n≠2*i by omega]

/-- The coefficient of magnitude two at the middle endpoint needs both
unit-weight leading terms. This holds for every choice of norm signs. -/
theorem leading_forces_equal {E F G : ℕ} {a b c : ℤ}
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=2 ∨ c= -2)
    (zero : a*(if 2*G=2*E then 1 else 0) +
      b*(if 2*G=2*F then 1 else 0) + c=0) : E=G ∧ F=G := by
  split_ifs at zero <;> rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
    rcases hc with rfl | rfl <;> omega

/-- If E is common and i is the largest source, the next highest degree
sees exactly those rows starting at i. -/
theorem second_digit {E i j : ℕ} (hi : i<E) (hj : j ≤ i) (h : ℤ) :
    rowDigit E j h (E+i) = if i=j then -(1+h) else 0 := by
  have a : E+i ≠ 2*E := by omega
  have b : E+i ≠ 2*j := by omega
  rcases eq_or_ne i j with rfl | c
  · simp [rowDigit, spike, a, b]
  · simp [rowDigit, spike, a, b, c]

/-- Under the height separation used in the argument, vanishing of all
signed coefficients forces the endpoints to coincide. If the resulting
three sources are distinct, the coefficient below the common top is
nonzero, regardless of the truncation choices. -/
theorem three_row_contradiction {E F G i j l : ℕ} {a b c h₁ h₂ h₃ : ℤ}
    (iE : i<E) (jF : j<F) (lG : l<G)
    (cut₁ : h₁=0 ∨ h₁=1) (cut₂ : h₂=0 ∨ h₂=1) (cut₃ : h₃=0 ∨ h₃=1)
    (ha : a=1 ∨ a= -1) (hb : b=1 ∨ b= -1) (hc : c=2 ∨ c= -2)
    (above₁ : E+i<2*G) (above₂ : F+j<2*G)
    (different : E=G → F=G → i≠j ∧ i≠l ∧ j≠l)
    (zero : ∀ p, a*rowDigit E i h₁ p+b*rowDigit F j h₂ p+c*rowDigit G l h₃ p=0) :
    False := by
  have top := zero (2*G)
  rw [leading_digit iE above₁, leading_digit jF above₂, leading_digit lG (by omega)] at top
  simp only [if_true, mul_one] at top
  obtain ⟨rfl,rfl⟩ := leading_forces_equal ha hb hc top
  obtain ⟨ij,il,jl⟩ := different rfl rfl
  let s := max i (max j l)
  have is : i ≤ s := le_max_left ..
  have js : j ≤ s := (le_max_left j l).trans (le_max_right ..)
  have ls : l ≤ s := (le_max_right j l).trans (le_max_right ..)
  have se : s<F := max_lt iE (max_lt jF lG)
  have term := zero (F+s)
  rw [second_digit se is,second_digit se js,second_digit se ls] at term
  have pick : s=i ∨ s=j ∨ s=l := by dsimp [s]; omega
  rcases pick with eq | eq | eq
  · rw [eq] at term
    simp [ij,il] at term
    rcases ha with rfl | rfl <;> rcases cut₁ with rfl | rfl <;> norm_num at term
  · rw [eq] at term
    simp [Ne.symm ij,jl] at term
    rcases hb with rfl | rfl <;> rcases cut₂ with rfl | rfl <;> norm_num at term
  · rw [eq] at term
    simp [Ne.symm il,Ne.symm jl] at term
    rcases hc with rfl | rfl <;> rcases cut₃ with rfl | rfl <;> norm_num at term

end DecimalBlocks.PrimeWindowGlobalProgressions
