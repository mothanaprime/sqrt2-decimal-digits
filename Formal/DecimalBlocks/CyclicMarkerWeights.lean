import Mathlib

namespace DecimalBlocks.CyclicMarkerWeights

open scoped BigOperators

/-- Summing a cyclic carry equation counts every incoming carry exactly once. -/
theorem carry_total {ι : Type*} [Fintype ι] (prev : Equiv.Perm ι) {b : ℕ}
    (hb : 2 ≤ b) (n c : ι → ℕ)
    (h : ∀ i, n i + c (prev i) = (b-1) + b*c i) :
    ∑ i, n i = (b-1) * (Fintype.card ι + ∑ i, c i) := by
  have eqn : (∑ i, (n i + c (prev i))) = ∑ i, ((b-1)+b*c i) :=
    Finset.sum_congr rfl (fun i _ => h i)
  simp only [Finset.sum_add_distrib, Equiv.sum_comp prev c, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, smul_eq_mul] at eqn
  have hm : b * (∑ i, c i) = (b-1)*(∑ i, c i) + (∑ i, c i) := by
    calc
      _ = ((b-1)+1)*(∑ i, c i) := by congr 1; omega
      _ = _ := by ring
  rw [hm, Nat.mul_comm (Fintype.card ι)] at eqn
  rw [Nat.mul_add]
  omega

theorem carry_equality {ι : Type*} [Fintype ι] (prev : Equiv.Perm ι) {b : ℕ}
    (hb : 2 ≤ b) (n c : ι → ℕ)
    (h : ∀ i, n i + c (prev i) = (b-1) + b*c i) :
    (∑ i, n i = (b-1)*Fintype.card ι) ↔ ∀ i, n i = b-1 := by
  constructor
  · intro he
    have ht := carry_total prev hb n c h
    rw [he, Nat.mul_add] at ht
    have hz : (b-1)*(∑ i, c i)=0 := by omega
    have hsum : (∑ i, c i)=0 := (Nat.mul_eq_zero.mp hz).resolve_left (by omega)
    have hall : ∀ i, c i = 0 := by simpa using hsum
    intro i
    simpa [hall] using h i
  · intro hconst
    simp [hconst,Nat.mul_comm]

private theorem power_mod_period {b m : ℕ} (hb : 2 ≤ b) (k : ℕ) :
    (b : ZMod (b^m-1))^(k%m) = (b : ZMod (b^m-1))^k := by
  have hbm : 1 ≤ b^m := pow_pos (show 0 < b by omega) _
  have hperiod : (b : ZMod (b^m-1))^m = 1 := by
    calc
      _ = ((b^m : ℕ) : ZMod (b^m-1)) := by norm_cast
      _ = (((b^m-1)+1 : ℕ) : ZMod (b^m-1)) :=
        congrArg (fun x : ℕ => (x : ZMod (b^m-1))) (by omega)
      _ = 1 := by simp
  calc
    _ = (b : ZMod (b^m-1))^(k%m) * ((b : ZMod (b^m-1))^m)^(k/m) := by simp [hperiod]
    _ = _ := by rw [← pow_mul, ← pow_add, Nat.mod_add_div]

/-- A positive sum of weighted powers divisible by b^m−1 has total weight
at least (b−1)m. The exponents can repeat or exceed m. -/
theorem marker_weight_lower {ι : Type*} [Fintype ι] {b m : ℕ} (hb : 2 ≤ b)
    (hm : 0 < m) (w e : ι → ℕ) (hn : ∃ i, 0 < w i)
    (hdiv : b^m-1 ∣ ∑ i, w i * b^(e i)) : (b-1)*m ≤ ∑ i, w i := by
  classical
  letI : NeZero m := ⟨hm.ne'⟩
  let val (j : Fin m) := ∑ i, w i * b^((e i+j.val)%m)
  have hbpos : 0 < b := by omega
  have hrot (j : Fin m) : b^m-1 ≤ val j := by
    have hd : b^m-1 ∣ val j := by
      apply (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mp
      have hcast := (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).mpr hdiv
      dsimp [val]
      push_cast at hcast ⊢
      simp_rw [power_mod_period hb, pow_add, ← mul_assoc]
      rw [← Finset.sum_mul, hcast, zero_mul]
    obtain ⟨i,hi⟩ := hn
    have hpos : 0 < val j :=
      (Nat.mul_pos hi (pow_pos hbpos _)).trans_le (Finset.single_le_sum
        (fun k _ => Nat.zero_le (w k*b^((e k+j.val)%m))) (Finset.mem_univ i))
    exact Nat.le_of_dvd hpos hd
  let geom := ∑ i : Fin m, b^i.val
  have hgpos : 0 < geom := (pow_pos hbpos (0 : Fin m).val).trans_le
    (Finset.single_le_sum (fun i _ => Nat.zero_le (b^(i : Fin m).val)) (Finset.mem_univ 0))
  have hgeom : geom * (b-1) = b^m-1 := by
    dsimp [geom]
    rw [Fin.sum_univ_eq_sum_range]
    exact geom_sum_mul_of_one_le (by omega) m
  have hperm (i : ι) : (∑ j : Fin m, b^((e i+j.val)%m)) = geom := by
    let r : Fin m := ⟨e i%m,Nat.mod_lt _ hm⟩
    have rot := Equiv.sum_comp (Equiv.addLeft r) (fun j : Fin m => b^j.val)
    simpa only [Equiv.coe_addLeft, Fin.val_add, r, Nat.mod_add_mod] using rot
  have total : (∑ j : Fin m, val j) = geom * ∑ i, w i := by
    dsimp [val]
    rw [Finset.sum_comm, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    rw [← Finset.mul_sum, hperm, Nat.mul_comm]
  have hl := Finset.sum_le_sum (s := Finset.univ) (fun j _ => hrot j)
  rw [total, ← hgeom] at hl
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hl
  apply Nat.le_of_mul_le_mul_left _ hgpos
  calc geom * ((b-1)*m) = m*(geom*(b-1)) := by ring
       _ ≤ _ := hl


/-- Ordinary base-b digit sum of any positive multiple of b^m−1. -/
theorem digit_sum_lower {b m N : ℕ} (hb : 2 ≤ b) (hm : 0 < m)
    (hN : 0 < N) (hdiv : b^m-1 ∣ N) : (b-1)*m ≤ (Nat.digits b N).sum := by
  let ds := Nat.digits b N
  have hvalue : (∑ i : Fin ds.length, ds.get i * b^i.val) = N := by
    simpa only [ds, Nat.ofDigits_eq_sum_mapIdx, List.mapIdx_eq_ofFn,
      List.sum_ofFn, List.get_eq_getElem, Nat.mul_comm] using Nat.ofDigits_digits b N
  have hn : ∃ i : Fin ds.length, 0 < ds.get i := by
    by_contra! h
    have hall (i : Fin ds.length) : ds.get i=0 := Nat.eq_zero_of_le_zero (h i)
    simp only [hall, zero_mul, Finset.sum_const_zero] at hvalue
    omega
  have hl := marker_weight_lower hb hm ds.get Fin.val hn (hvalue ▸ hdiv)
  simpa only [← List.sum_ofFn, List.ofFn_get, ds] using hl

end DecimalBlocks.CyclicMarkerWeights
