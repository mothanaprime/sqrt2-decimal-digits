import Mathlib.Tactic

namespace DecimalBlocks.CarrySpikeReconstruction

/-- Linearize the central difference in a ring in which products of the
changes vanish, e.g. polynomials truncated before twice the first change. -/
theorem linearize {R : Type*} [CommRing R] (P D J u v g a b c : R)
    (ha : a*a = 0) (hb : b*b = 0) (hac : a*c = 0) (hbc : b*c = 0) :
    let f := fun x y z : R => 2*(y-x)*z + P*(D*(x^2+y^2)+2*J*(x+y))
    f (u+a) (v+b) (g+c) - f u v g =
      2*(v-u)*c + 2*b*(g+P*(D*v+J)) - 2*a*(g-P*(D*u+J)) := by
  dsimp
  linear_combination P*D*ha + P*D*hb + 2*hbc - 2*hac

/-- Each state stores the signed threshold differences and the shifted
digit differences, most recent first.  A common preceding parity label
leaves {-1,0,1} for the signed threshold difference. -/
abbrev Row := List Int × List Int

def step (r : Row) : List Row :=
  let (a,b) := r
  let c : List Int := [61,62,33,76,43,93,29,70,69,0,37,8]
  let t := (List.zipWith (· * ·) c a).sum - b[6]?.getD 0 + b[11]?.getD 0
  [(-1 : Int),0,1].filterMap fun x =>
    let y := x+t
    if -99 ≤ y ∧ y ≤ 99 ∧ (a[5]?.getD 0)*y ≤ 0 then some (x::a,y::b)
    else none

def rows : Nat → List Row
  | 0 => [([1],[1])]
  | n+1 => (rows n).flatMap step

set_option maxRecDepth 5000 in
set_option maxHeartbeats 8000000 in
theorem dead : rows 12 = [] := by decide +kernel

/-- The sharp lower bound at the negative real radius. -/
theorem negativeRadius (x y b t : ℝ) (hy : y < x)
    (hs : t^2 = 2)
    (he : 2*(x-y)*b = 101*(x^2+y^2)) :
    101*x*(t-1) ≤ b := by
  by_contra! h
  have hm := mul_lt_mul_of_pos_left h (show 0 < 2*(x-y) by linarith)
  nlinarith [sq_nonneg (x-y-t*x), show t^2*x^2 = 2*x^2 by rw [hs]]

end DecimalBlocks.CarrySpikeReconstruction
