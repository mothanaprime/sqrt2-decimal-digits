import DecimalBlocks.RatioCylinder
import DecimalBlocks.ExtraForbiddenWord

namespace DecimalBlocks.RatioWitness
open Filter Finset ExtraForbiddenWord
open scoped Topology

/-- The multipliers indexed by S and their c-fold dilates eventually avoid seven. -/
def Simultaneous (x : ℝ) (c a : ℕ) (S : Finset ℕ) : Prop :=
  ∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7 ∧
    decimalDigit ((c:ℝ)*(((a+i:ℕ):ℝ)*x)) n≠7

private theorem exists_ratio_language (c : ℕ) (hc : 0<c) (nonshift : ∀ j : ℕ, c≠10^j) :
    ∃ (K : ℕ) (w : Fin K → Fin 10), 0<K ∧ (∀ i, w i≠7) ∧
      ∀ (x : ℝ), 0≤x → Irrational x → ∀ (a r : ℕ) (S : Finset ℕ),
        (∀ i∈S, i<10^r) → Simultaneous x c a S → S.card≤11*(allowedWords r w).card := by
  obtain ⟨K,w,hK,clean,force⟩ := exists_forcing_word c hc nonshift
  refine ⟨K,w,hK,clean,?_⟩
  intro x hx irr a r S short bad
  apply exceptional_extra_word_windows x hx irr a r w S short
  intro i hi
  obtain ⟨N,cut⟩ := eventually_atTop.mp (bad i hi)
  apply eventually_atTop.mpr
  refine ⟨N,fun n hn => ⟨(cut n hn).1,fun hit => ?_⟩⟩
  obtain ⟨j,_,seven⟩ := force _ (by positivity) n hit
  exact (cut (n+j) (by omega)).2 seven

/-- For each non-decimal-shift ratio the full blocks have strictly fewer
than nine choices per digit on average. The length K depends only on c. -/
theorem nonshift_ratio_windows (c : ℕ) (hc : 0<c) (nonshift : ∀ j : ℕ, c≠10^j) :
    ∃ K>0, ∀ (x : ℝ), 0≤x → Irrational x → ∀ (a r : ℕ) (S : Finset ℕ),
      (∀ i∈S, i<10^r) → Simultaneous x c a S →
      S.card≤11*((9^K-1)^(r/K)*9^(r%K)) := by
  obtain ⟨K,w,hK,clean,cap⟩ := exists_ratio_language c hc nonshift
  refine ⟨K,hK,fun x hx irr a r S hs hp => (cap x hx irr a r S hs hp).trans ?_⟩
  exact Nat.mul_le_mul_left 11 (allowedWords_card r w hK clean)

/-- Uniform little-o of nine to the r on every translated interval for the
simultaneous exceptions at any fixed positive non-shift ratio. -/
theorem nonshift_ratio_little_o (c : ℕ) (hc : 0<c) (nonshift : ∀ j : ℕ, c≠10^j)
    (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (x : ℝ), 0≤x → Irrational x → ∀ (a : ℕ) (S : Finset ℕ),
      (∀ i∈S, i<10^r) → Simultaneous x c a S → (S.card:ℝ)<ε*9^r := by
  obtain ⟨K,w,hK,clean,cap⟩ := exists_ratio_language c hc nonshift
  have lim : Tendsto (fun r : ℕ => 11*(((allowedWords r w).card:ℝ)/9^r))
        atTop (𝓝 0) := by simpa using (allowedWords_ratio_zero w hK clean).const_mul (11:ℝ)
  obtain ⟨R,bound⟩ := eventually_atTop.mp (lim.eventually_lt_const hε)
  refine ⟨R,fun r hr x hx irr a S hs hp => ?_⟩
  have b : (S.card:ℝ) ≤ 11*((allowedWords r w).card:ℝ) := by exact_mod_cast cap x hx irr a r S hs hp
  have h := bound r hr
  rw [←mul_div_assoc] at h
  exact b.trans_lt ((div_lt_iff₀ (by positivity)).mp h)

/-- A pair of irrational limit points related by a non-shift integer ratio
transfers the uniform little-o bound to every exceptional multiplier of x. -/
theorem nonshift_limit_little_o (c : ℕ) (hc : 0<c) (nonshift : ∀ j : ℕ, c≠10^j)
    (ε : ℝ) (hε : 0<ε) :
    ∃ R : ℕ, ∀ r ≥ R, ∀ (x y : ℝ), 0≤x → 0≤y → Irrational y →
      TwoMarkers.IsDecimalLimit x y → TwoMarkers.IsDecimalLimit x ((c:ℝ)*y) →
      ∀ (a : ℕ) (S : Finset ℕ), (∀ i∈S, i<10^r) →
      (∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n≠7) →
      (S.card:ℝ)<ε*9^r := by
  obtain ⟨R,bound⟩ := nonshift_ratio_little_o c hc nonshift ε hε
  refine ⟨R,fun r hr x y hx hy irr one two a S short avoid => ?_⟩
  apply bound r hr y hy irr a S short
  intro i hi
  apply Eventually.of_forall
  intro n
  have one' := TwoMarkers.limit_avoids hx hy irr one _ (avoid i hi) n
  have two' := TwoMarkers.limit_avoids hx (mul_nonneg (Nat.cast_nonneg c) hy)
    (irr.natCast_mul hc.ne') two _ (avoid i hi) n
  exact ⟨one',by simpa only [mul_left_comm (c:ℝ)] using two'⟩

end DecimalBlocks.RatioWitness
