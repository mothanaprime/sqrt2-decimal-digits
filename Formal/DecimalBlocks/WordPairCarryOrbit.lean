import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

namespace DecimalBlocks.WordPairCarryOrbit

/-- Linearization of multiplication by the base modulo the squared denominator. -/
theorem power_lift (q u n : ℕ) :
    ∃ k : ℕ, (1 + u*q)^n = 1 + n*u*q + k*q^2 := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨n*u^2 + k*(1+u*q), ?_⟩
    rw [pow_succ, hk]
    ring

/-- Least nonnegative residue at the nth step. Here q = g*P, and the
starting coordinate modulo q is j+g*h with j<g. -/
theorem orbit_residue (q g P U r j h n : ℕ) (hq : q=g*P) (hP : 0<P)
    (hr : r<q) (hj : j<g) :
    ((r + q*(j+g*h)) * (1+(g*U)*q)^n) % q^2 =
      r + q*(j+g*((h+n*(U*r))%P)) := by
  let a := h+n*(U*r)
  obtain ⟨k,hk⟩ := power_lift q (g*U) n
  have hdecomp : a = a%P + P*(a/P) := (Nat.mod_add_div a P).symm
  have hrewrite : (r+q*(j+g*h))*(1+g*U*q)^n =
      (r + q*(j+g*(a%P))) +
        q^2*((r+q*(j+g*h))*k + (j+g*h)*n*g*U + a/P) := by
    rw [hk]
    calc
      _ = r+q*(j+g*a)+q^2*((r+q*(j+g*h))*k+(j+g*h)*n*g*U) := by
        dsimp [a]
        ring
      _ = _ := by
        conv_lhs => enter [1,2,2,2,2]; rw [hdecomp]
        rw [hq]
        ring
  have hlt : r+q*(j+g*(a%P)) < q^2 := by
    have hl : a%P < P := Nat.mod_lt _ hP
    have hindex : j+g*(a%P)<q := calc
      j+g*(a%P) < g+g*(a%P) := Nat.add_lt_add_right hj _
      _ = g*((a%P)+1) := by ring
      _ ≤ q := hq ▸ Nat.mul_le_mul_left _ hl
    have hbound := Nat.mul_le_mul_left q (Nat.succ_le_of_lt hindex)
    rw [Nat.mul_succ] at hbound
    nlinarith
  rw [hrewrite, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt]

/-- A full cycle on the reduced coordinate permutes all residues. -/
theorem affine_sum (P h step : ℕ) (hP : 0<P) (hunit : step.Coprime P) :
    (∑ i ∈ Finset.range P, (h+i*step)%P)*2 = P*(P-1) := by
  cases P with
  | zero => omega
  | succ k =>
    let u := ZMod.unitOfCoprime step hunit
    let e := (Units.mulLeft u).trans (Equiv.addLeft (h : ZMod (k+1)))
    have hs := e.sum_comp ZMod.val
    change (∑ i : ZMod (k+1), ((h : ZMod (k+1)) + (u : ZMod (k+1))*i).val) =
      ∑ i : ZMod (k+1), i.val at hs
    rw [show (u : ZMod (k+1)) = step from ZMod.coe_unitOfCoprime ..] at hs
    let f := (ZMod.finEquiv (k+1)).toEquiv
    let score := fun i : ZMod (k+1) => ((h : ZMod (k+1)) + (step : ZMod (k+1))*i).val
    have hv (i : Fin (k+1)) : (f i).val = i.val := rfl
    have hf (i : Fin (k+1)) : score (f i) = (h+i.val*step)%(k+1) := by
      have hi : f i = (i.val : ZMod (k+1)) := (ZMod.natCast_zmod_val (f i)).symm
      dsimp only [score]
      rw [hi, mul_comm, ← Nat.cast_mul, ← Nat.cast_add, ZMod.val_natCast]
    have ht : (∑ i : Fin (k+1), score (f i)) = ∑ i : Fin (k+1), (f i).val := by
      rw [f.sum_comp score, f.sum_comp ZMod.val]
      exact hs
    simp_rw [hf, hv] at ht
    rw [Fin.sum_univ_eq_sum_range (fun i => (h+i*step)%(k+1)),
        Fin.sum_univ_eq_sum_range (fun i => i)] at ht
    rw [ht]
    exact Finset.sum_range_id_mul_two _

/-- The exact numerator sum along a full orbit. Dividing by 2Pq² gives
the mean fractional phase and makes the minimizing coset (j = 0) explicit. -/
theorem full_orbit_sum (q g P U r j h : ℕ) (hq : q=g*P) (hP : 0<P)
    (hr : r<q) (hj : j<g) (hunit : (U*r).Coprime P) :
    (∑ n ∈ Finset.range P, ((r+q*(j+g*h))*(1+(g*U)*q)^n)%q^2)*2 =
      2*P*(r+q*j)+(q*g)*P*(P-1) := by
  simp_rw [orbit_residue q g P U r j h _ hq hP hr hj]
  have hc := affine_sum P h (U*r) hP hunit
  have hd (n : ℕ) : r+q*(j+g*((h+n*(U*r))%P)) =
      (r+q*j)+(q*g)*((h+n*(U*r))%P) := by ring
  simp_rw [hd]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
  set z := ∑ n ∈ Finset.range P, (h+n*(U*r))%P with hz
  change (P*(r+q*j)+(q*g)*z)*2 = _
  calc
    _ = 2*P*(r+q*j)+(q*g)*(z*2) := by ring
    _ = _ := by rw [hz, hc]; ring

/-- Dividing u and q by their gcd produces a reduced unit step even after
multiplication by a residue r coprime to q. -/
theorem reduced_step_unit (q u r : ℕ) (hq : 0<q) (hr : r.Coprime q) :
    ((u/u.gcd q)*r).Coprime (q/u.gcd q) := by
  have h := Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_right u hq)
  have hd : q/u.gcd q ∣ q := Nat.div_dvd_of_dvd (Nat.gcd_dvd_right u q)
  exact h.mul (hr.coprime_dvd_right hd)

end DecimalBlocks.WordPairCarryOrbit
