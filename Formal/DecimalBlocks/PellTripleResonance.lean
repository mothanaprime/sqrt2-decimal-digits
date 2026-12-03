import Mathlib.Tactic

namespace DecimalBlocks.PellTripleResonance

private def orbit (p q : ℤ) : Prop :=
  (p % 35 = 1 ∧ q % 35 = 0) ∨
  (p % 35 = 3 ∧ q % 35 = 2) ∨
  (p % 35 = 17 ∧ q % 35 = 12) ∨
  (p % 35 = 29 ∧ q % 35 = 0) ∨
  (p % 35 = 17 ∧ q % 35 = 23) ∨
  (p % 35 = 3 ∧ q % 35 = 33)

private theorem up (p q : ℤ) (h : orbit p q) :
    orbit (3*p+4*q) (2*p+3*q) := by
  rcases h with h|h|h|h|h|h
  · exact Or.inr (Or.inl (by omega))
  · exact Or.inr (Or.inr (Or.inl (by omega)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by omega))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl (by omega)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (by omega)))))
  · exact Or.inl (by omega)

private theorem pellOrbit (q : ℕ) (p : ℤ) (hp : 0 ≤ p)
    (he : p^2 - 2*(q:ℤ)^2 = 1) : orbit p q := by
  induction q using Nat.strong_induction_on generalizing p with
  | h q ih =>
    by_cases hz : q = 0
    · subst q
      have h : p = 1 := by
        push_cast at he
        by_cases h : p ≤ 1
        · by_contra hn
          have : p = 0 := by omega
          subst p
          norm_num at he
        · have h2 : 2 ≤ p := by omega
          nlinarith
      subst p
      norm_num [orbit]
    by_cases ho : q = 1
    · subst q
      push_cast at he
      by_cases h : p ≤ 1
      · nlinarith
      · have h2 : 2 ≤ p := by omega
        nlinarith
    have hq : (2:ℤ) ≤ q := by omega
    have h1 : 0 ≤ 3*(q:ℤ)-2*p := by
      by_contra! h
      nlinarith [mul_pos (show 0 < 2*p-3*(q:ℤ) by omega)
        (show 0 < 2*p+3*(q:ℤ) by omega)]
    have h2 : 0 ≤ 3*p-4*(q:ℤ) := by
      by_contra! h
      nlinarith [mul_pos (show 0 < 4*(q:ℤ)-3*p by omega)
        (show 0 < 4*(q:ℤ)+3*p by omega)]
    have h3 : 3*(q:ℤ)-2*p < q := by
      by_contra! h
      nlinarith [mul_nonneg (show 0 ≤ (q:ℤ)-p by omega)
        (show 0 ≤ (q:ℤ)+p by omega)]
    let t := (3*(q:ℤ)-2*p).toNat
    have ht : (t:ℤ) = 3*(q:ℤ)-2*p := Int.toNat_of_nonneg h1
    have h := up _ _ (ih t (by omega) _ h2 (by rw [ht]; nlinarith))
    rw [ht, show 3*(3*p-4*(q:ℤ))+4*(3*(q:ℤ)-2*p)=p by ring,
        show 2*(3*p-4*(q:ℤ))+3*(3*(q:ℤ)-2*p)=q by ring] at h
    exact h

theorem five_forces_seven (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (he : p^2 - 2*q^2 = 1) (hf : 5 ∣ q) : 7 ∣ q := by
  have h := pellOrbit q.toNat p hp (by rwa [Int.toNat_of_nonneg hq])
  rw [Int.toNat_of_nonneg hq] at h
  unfold orbit at h
  omega

private theorem reduced (p q a : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (ha : a ≠ 0) (ha' : 0 ≤ a) (hp' : a ∣ p) (hq' : (5*a) ∣ q)
    (he : p^2 - 2*q^2 = a^2) : 7 ∣ q := by
  obtain ⟨u,rfl⟩ := hp'
  obtain ⟨v,rfl⟩ := hq'
  have hu : 0 ≤ u := by
    by_contra! h
    exact (not_lt_of_ge hp) (mul_neg_of_pos_of_neg (by omega) h)
  have hv : 0 ≤ v := by
    by_contra! h
    exact (not_lt_of_ge hq) (mul_neg_of_pos_of_neg (by omega) h)
  have hw : u^2-2*(5*v)^2=1 := by
    apply mul_left_cancel₀ (pow_ne_zero 2 ha)
    linear_combination he
  have hz := five_forces_seven u (5*v) hu (by omega) hw (by omega)
  rw [show 5*a*v=a*(5*v) by ring]
  exact dvd_mul_of_dvd_right hz a

private theorem residue (x : Fin 80) :
    let d := ((x.val:ℤ)^2)%80
    1 ≤ d → d ≤ 17 →
    d=1 ∨ (d=4 ∧ (x.val:ℤ)%2=0) ∨ d=9 ∨ (d=16 ∧ (x.val:ℤ)%4=0) := by
  revert x
  decide

theorem no_crossing (p q : ℤ) (hp : 0 ≤ p) (hq : 0 ≤ q)
    (h80 : 40 ∣ q) (h3 : ¬3 ∣ q) (h7 : ¬7 ∣ q)
    (lo : 1 ≤ p^2-2*q^2) (hi : p^2-2*q^2 ≤ 17) : False := by
  let x : Fin 80 := ⟨(p%80).toNat,by omega⟩
  have hx : (x.val:ℤ)=p%80 := by simp [x, Int.toNat_of_nonneg (show 0 ≤ p%80 by omega)]
  have hr : p^2-2*q^2=(x.val:ℤ)^2%80 := by
    have hmod : (p^2-2*q^2)%80=p^2%80 := by
      obtain ⟨v,rfl⟩ := h80
      have : 2*(40*v)^2=(40*v^2)*80 := by ring
      rw [this,Int.sub_emod,Int.mul_emod (40*v^2) 80]
      norm_num
    rw [hx,pow_two (p%80),←Int.mul_emod]
    rw [←pow_two p]
    omega
  rcases residue x (by omega) (by omega) with h|h|h|h
  · exact h7 (reduced p q 1 hp hq (by decide) (by decide) (by omega) (by omega) (by norm_num; omega))
  · exact h7 (reduced p q 2 hp hq (by decide) (by decide) (by omega) (by omega) (by norm_num; omega))
  · have hn : (p^2-2*q^2)%3=0 := by omega
    rw [pow_two,pow_two,Int.sub_emod,Int.mul_emod 2,Int.mul_emod p p,Int.mul_emod q q] at hn
    have hp3 : p%3=0 ∨ p%3=1 ∨ p%3=2 := by omega
    have hq3 : q%3=1 ∨ q%3=2 := by omega
    rcases hp3 with h|h|h <;> rcases hq3 with g|g <;> rw [h,g] at hn <;> norm_num at hn
  · exact h7 (reduced p q 4 hp hq (by decide) (by decide) (by omega) (by omega) (by norm_num; omega))

theorem cancel (s : ℝ) :
    1 - 5 * (-17+12*s) + 14 * ((-43+30*s)/7) = 0 := by ring

end DecimalBlocks.PellTripleResonance
