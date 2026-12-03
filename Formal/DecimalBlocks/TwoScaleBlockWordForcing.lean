import DecimalBlocks.NineRowForbiddenDigits

namespace DecimalBlocks.TwoScaleBlockWordForcing

/-- The two prescribed special indices cannot coincide modulo an even base. -/
theorem distinct_prescriptions (w h m : ℤ) : 2*w+1 ≠ (2*h)*m := by
  rw [mul_assoc]
  omega

/-- At the small first-stage gap the new scaled source coordinate has the
prescribed signed displacement, up to the integer `n`. -/
theorem scaled_source (B σ y d n : ℝ) (hB : B ≠ 0) :
    B * (σ * ((y-d)/B) + n/B) = σ*(y-d)+n := by
  field_simp

private def subword (x start : ℕ) := x / 10^(8-start) % 1000

/-- The same two ten-digit rows, read at the chosen three-digit window for
each omitted digit, give ten empty terminal arrays. The first row is
0802765191; its leading zero is implicit in the fixed-width projection. -/
theorem same_ten_columns :
    [(0,2),(1,8),(2,3),(3,3),(4,1),(5,7),(6,5),(7,8),(8,8),(9,3)].all
      (fun (e,s) => !NineRowForbiddenDigits.possible 3 e
        (subword 802765191 s) (subword 4621857000 s)) = true := by
  native_decide

end DecimalBlocks.TwoScaleBlockWordForcing
