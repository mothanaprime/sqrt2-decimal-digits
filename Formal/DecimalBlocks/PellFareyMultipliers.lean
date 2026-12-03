import Mathlib.Tactic

namespace DecimalBlocks.PellFareyMultipliers

/-- Two short-arc hits yield identical rational labels by an integer determinant. -/
theorem hit_determinant {p q : ℕ} {a b : ℤ} {θ ρ : ℝ}
    (hp : 0<p) (hq : 0<q) (scale : ((p:ℝ)+q)*ρ ≤ 1)
    (ha : |(p:ℝ)*θ-a|<ρ) (hb : |(q:ℝ)*θ-b|<ρ) :
    (q:ℤ)*a=(p:ℤ)*b := by
  replace ha := abs_lt.mp ha
  replace hb := abs_lt.mp hb
  have pr : (0:ℝ)<p := by exact_mod_cast hp
  have qr : (0:ℝ)<q := by exact_mod_cast hq
  have a₁ := mul_lt_mul_of_pos_left ha.1 qr
  have a₂ := mul_lt_mul_of_pos_left ha.2 qr
  have b₁ := mul_lt_mul_of_pos_left hb.1 pr
  have b₂ := mul_lt_mul_of_pos_left hb.2 pr
  have lo : (-1:ℝ)<q*(a:ℝ)-p*(b:ℝ) := by linarith only [a₂,b₁,scale]
  have hi : (q:ℝ)*a-p*(b:ℝ)<1 := by linarith only [a₁,b₂,scale]
  have lo' : (-1:ℤ)<q*a-p*b := by exact_mod_cast lo
  have hi' : (q:ℤ)*a-p*b<1 := by exact_mod_cast hi
  omega

/-- For coprime multipliers, their common rational label is an integer. -/
theorem coprime_hits {p q : ℕ} {a b : ℤ} {θ ρ : ℝ}
    (hp : 0<p) (hq : 0<q) (cop : p.Coprime q) (scale : ((p:ℝ)+q)*ρ≤1)
    (ha : |(p:ℝ)*θ-a|<ρ) (hb : |(q:ℝ)*θ-b|<ρ) :
    ∃ z : ℤ, a=p*z ∧ b=q*z ∧ |θ-z|<ρ/p := by
  have det := hit_determinant hp hq scale ha hb
  obtain ⟨s,t,bez⟩ := cop.cast (R:=ℤ)
  let z := s*a+t*b
  have az : a=(p:ℤ)*z := by
    calc a = (s*p+t*q)*a := by rw [bez,one_mul]
         _ = (p:ℤ)*z := by dsimp [z]; linear_combination t*det
  have bz : b=(q:ℤ)*z := by
    calc b = (s*p+t*q)*b := by rw [bez,one_mul]
         _ = (q:ℤ)*z := by dsimp [z]; linear_combination -s*det
  have pr : 0<(p:ℝ) := by exact_mod_cast hp
  refine ⟨z,az,bz,(lt_div_iff₀ pr).mpr ?_⟩
  rw [az,Int.cast_mul,Int.cast_natCast,←mul_sub,abs_mul,abs_of_pos pr] at ha
  simpa only [mul_comm (p:ℝ)] using ha

/-- Two distinct prime hits in (M/2,M] force the underlying phase into the
narrower radius 4/(NM). All arc tests retain strict endpoints. -/
theorem two_prime_hits {p q M N : ℕ} {θ : ℝ}
    (pp : Nat.Prime p) (qp : Nat.Prime q) (distinct : p≠q)
    (hM : 0<M) (large : M≤2*p) (pM : p≤M) (qM : q≤M) (MN : 4*M≤N)
    (hp : ∃ a : ℤ, |(p:ℝ)*θ-a|<2/(N:ℝ))
    (hq : ∃ b : ℤ, |(q:ℝ)*θ-b|<2/(N:ℝ)) :
    ∃ z : ℤ, |θ-z|<4/((N:ℝ)*M) := by
  obtain ⟨a,ha⟩ := hp
  obtain ⟨b,hb⟩ := hq
  have npos : 0<(N:ℝ) := by exact_mod_cast (show 0<N by omega)
  have mpos : 0<(M:ℝ) := by exact_mod_cast hM
  have ppos : 0<(p:ℝ) := by exact_mod_cast pp.pos
  have scale : ((p:ℝ)+q)*(2/(N:ℝ))≤1 := by
    rw [←mul_div_assoc,div_le_iff₀ npos,one_mul]
    exact_mod_cast (show (p+q)*2 ≤ N by omega)
  obtain ⟨z,_,_,hz⟩ := coprime_hits pp.pos qp.pos
    ((Nat.coprime_primes pp qp).mpr distinct) scale ha hb
  refine ⟨z,hz.trans_le ?_⟩
  rw [div_div,div_le_div_iff₀ (mul_pos npos ppos) (mul_pos npos mpos)]
  have hh : (M:ℝ)≤2*p := by exact_mod_cast large
  linarith only [mul_le_mul_of_nonneg_left hh npos.le]

end DecimalBlocks.PellFareyMultipliers
