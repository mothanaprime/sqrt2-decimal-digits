import Mathlib.Tactic

/-! Certificates for adjacent sums of ten equal-width source words, each
avoiding the same prescribed decimal digit. Incoming row carries may vary
independently. Arrays are indexed by the value of the source word. -/

namespace DecimalBlocks.NineRowForbiddenDigits

def permitted (e : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | w+1, x => x%10 != e && permitted e w (x/10)

def initial (w e : ℕ) : Array Bool :=
  Array.ofFn (n := 10^w) (fun i => permitted e w i.val)

/-- For a fixed next source y the two possible predecessor values, reduced
modulo 10^w, are t-y and t-y-1. -/
def step (w e : ℕ) (s : Array Bool) (t : ℕ) : Array Bool :=
  let m := 10^w
  Array.ofFn (n := m) (fun i => permitted e w i.val &&
    (s.getD ((t+m-i.val)%m) false || s.getD ((t+m-i.val-1)%m) false))

def alternating (a b : ℕ) : List ℕ := [a,b,a,b,a,b,a,b,a]

def terminal (w e a b : ℕ) : Array Bool :=
  (alternating a b).foldl (step w e) (initial w e)

def possible (w e a b : ℕ) : Bool := (terminal w e a b).any id

/-- All ten obstructions at width three; leading zeroes are counted by
`permitted`. Both members of each decimal complement pair are checked. -/
theorem width_three_all_digits :
    [(0,20,202),(1,787,878),(2,10,101),(3,232,323),(4,334,444),
     (5,665,555),(6,767,676),(7,989,898),(8,212,121),(9,979,797)].all
      (fun (e,a,b) => !possible 3 e a b) = true := by native_decide

/-- Two-digit phases for every forbidden digit. For width four both
orientations are stored as the actual four-digit words. -/
theorem alternating_phases_all_digits :
    [(0,4,2020,202),(1,4,2020,202),(2,3,10,101),(3,3,232,323),
     (4,4,4545,5454),(5,4,5454,4545),(6,3,767,676),(7,3,989,898),
     (8,4,7979,9797),(9,3,979,797)].all
      (fun (e,w,a,b) => !possible w e a b) = true := by native_decide

theorem width_two_endpoints : possible 2 0 0 20 = false ∧
    possible 2 9 99 79 = false := by native_decide

/-- If nonzero units add to zero modulo the base, the carry into the next
column equals one for either permitted incoming carry. -/
theorem endpoint_units_carry (b x y c : ℕ) (hx : 0 < x) (hy : 0 < y)
    (hxb : x < b) (hyb : y < b) (hc : c ≤ 1) (target : (x+y+c)%b=0) :
    x+y+c = b := by
  have total : x+y+c < 2*b := by omega
  have split := Nat.mod_add_div (x+y+c) b
  rw [target, Nat.zero_add] at split
  have positive : 0 < (x+y+c)/b := by
    apply Nat.pos_of_ne_zero
    intro hz
    rw [hz, Nat.mul_zero] at split
    omega
  have small : (x+y+c)/b < 2 := (Nat.div_lt_iff_lt_mul (by omega)).mpr (by omega)
  have one : (x+y+c)/b = 1 := by omega
  simpa [one] using split.symm

end DecimalBlocks.NineRowForbiddenDigits
