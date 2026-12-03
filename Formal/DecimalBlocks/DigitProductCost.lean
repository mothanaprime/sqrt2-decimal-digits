import DecimalBlocks.ZeroPairBudget

namespace DecimalBlocks.ThirtyFour.ZeroPairs
noncomputable section

private theorem two_place_budget (k : ℤ) (hk : k.natAbs≤49) :
    let z := 9*k
    90*|z-10*((z+5)/10)| + 9*|z-100*((z+50)/100)| + |z| ≤ 900 := by
  have table : ∀ i : Fin 99, let z := 9*((i.val:ℤ)-49)
      90*|z-10*((z+5)/10)| + 9*|z-100*((z+50)/100)| + |z| ≤ 900 := by decide +kernel
  have hbound := Int.natCast_natAbs k
  have klo : -49≤k := by omega
  let i : Fin 99 := ⟨(k+49).toNat,by omega⟩
  have e : (i.val:ℤ)-49=k := by dsimp [i]; omega
  simpa only [e] using table i

private theorem circ_distance (x : ℝ) (a : ℤ) : circ x ≤ |x-(a:ℝ)| := by
  simpa only [circ, UnitAddCircle.norm_eq] using round_le x a

/-- A digit product of magnitude at most 49, multiplied by 9, costs at most
one unit over any finite number of decimal scales. -/
theorem product_cost (n : ℕ) (k : ℤ) (hk : k.natAbs ≤ 49) :
    energy n ((9*k:ℤ):ℝ) ≤ 1 := by
  let z := 9*k
  let a := (z+5)/10
  let b := (z+50)/100
  have cert : 90*|(z:ℝ)-10*(a:ℝ)| + 9*|(z:ℝ)-100*(b:ℝ)| + |(z:ℝ)| ≤ 900 := by
    exact_mod_cast (two_place_budget k hk)
  have d₁ := circ_distance ((z:ℝ)/10) a
  have d₂ := circ_distance ((z:ℝ)/100) b
  rw [show (z:ℝ)/10-(a:ℝ)=((z:ℝ)-10*(a:ℝ))/10 by ring, abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤10)] at d₁
  rw [show (z:ℝ)/100-(b:ℝ)=((z:ℝ)-100*(b:ℝ))/100 by ring, abs_div, abs_of_nonneg (by norm_num : (0:ℝ)≤100)] at d₂
  have plus : energy (n+2) (z:ℝ) ≤ 1 := by
    rw [energy_succ,energy_succ,show (z:ℝ)/10/10=(z:ℝ)/100 by ring]
    have rest := energy_bound n ((z:ℝ)/100)
    rw [abs_div,abs_of_nonneg (by norm_num : (0:ℝ)≤100)] at rest
    linarith only [cert,d₁,d₂,rest]
  exact ((energy_mono n _).trans (energy_mono (n+1) _)).trans plus

end
end DecimalBlocks.ThirtyFour.ZeroPairs
