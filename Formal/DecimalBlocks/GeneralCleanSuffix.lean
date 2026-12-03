import DecimalBlocks.SparseCopies

namespace DecimalBlocks.SparseCopies

open Finset

private theorem clean_zero : clean 0 := by simp [clean]

private theorem clean_one : clean 1 := by
  intro j
  cases j with
  | zero => decide
  | succ j =>
    have h : 1 < (10:ℕ)^(j+1) := one_lt_pow₀ (by decide) (by omega)
    simp [Nat.div_eq_of_lt h]

/-- Concatenating two clean decimal words does not introduce a seven. -/
theorem clean_append (u v K : ℕ) (small : v<10^K) (hu : clean u)
    (hv : clean v) : clean (10^K*u+v) := by
  intro j
  by_cases hj : j<K
  · have split : 10^K*u=10^j*(10*(10^(K-(j+1))*u)) := by
      rw [←Nat.mul_assoc 10,←pow_succ',←Nat.mul_assoc,←pow_add]
      congr 2
      omega
    rw [split,Nat.mul_add_div (by positivity),Nat.mul_add_mod]
    exact hv j
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show K≤j by omega)
    rw [pow_add,←Nat.div_div_eq_div_mul,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt small,
        Nat.add_zero]
    exact hu a

/-- A fixed-length clean suffix completes every input prefix to a multiple of b;
leading zeros in the suffix are allowed. -/
theorem exists_clean_suffix (b : ℕ) (hb : 0<b) :
    ∃ K : ℕ, ∀ u : ℕ, ∃ v < 10^K, clean v ∧ b ∣ 10^K*u+v := by
  let f (j : ℕ) := 10^j % b
  obtain ⟨h,H,lt,same⟩ := Set.Finite.exists_lt_map_eq_of_forall_mem
    (f := f) (t := Set.Iio b) (fun j => Nat.mod_lt _ hb) (Set.finite_Iio b)
  let d := H-h
  have dh : 0<d := by dsimp [d]; omega
  have per : 10^(h+d) ≡ 10^h [MOD b] := by
    change 10^(h+d)%b=10^h%b
    rw [show h+d=H by dsimp [d]; omega]
    exact same.symm
  have powers (j : ℕ) : 10^(h+j*d) ≡ 10^h [MOD b] := by
    induction j with
    | zero => simp [Nat.ModEq]
    | succ j ih =>
      rw [show h+(j+1)*d=(h+j*d)+d by ring,pow_add]
      exact (ih.mul_right _).trans (by rwa [←pow_add])
  have suffix (j : ℕ) : ∃ v<10^(h+j*d), clean v ∧ v ≡ 10^h*j [MOD b] := by
    induction j with
    | zero => exact ⟨0,by positivity,clean_zero,by simp [Nat.ModEq]⟩
    | succ j ih =>
      obtain ⟨v,small,ok,residue⟩ := ih
      let P := 10^(h+j*d)
      have grows : 2*P ≤ 10^(h+(j+1)*d) := by
        rw [show h+(j+1)*d=(h+j*d)+d by ring,pow_add]
        dsimp [P]
        have g := one_lt_pow₀ (by decide : 1<(10:ℕ)) dh.ne'
        simpa [Nat.mul_comm] using (Nat.mul_le_mul_right (10^(h+j*d)) (show 2≤10^d by omega))
      refine ⟨P+v,(by omega : P+v<10^(h+(j+1)*d)),?_,?_⟩
      · simpa [P] using clean_append 1 v (h+j*d) small clean_one ok
      · simpa [P,Nat.mul_succ,add_comm] using (powers j).add residue
  refine ⟨h+b*d,fun u => ?_⟩
  let r := b-u%b
  have hr : r≤b := Nat.sub_le _ _
  have cancel : u+r ≡ 0 [MOD b] := by
    have add := (Nat.mod_modEq u b).symm.add_right r
    rw [show u%b+r=b by dsimp [r]; have := Nat.mod_lt u hb; omega] at add
    exact add.trans (dvd_refl b).modEq_zero_nat
  obtain ⟨v,small,ok,residue⟩ := suffix r
  refine ⟨v,small.trans_le (Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left
    (Nat.mul_le_mul_right d hr) h)),ok,Nat.modEq_zero_iff_dvd.mp ?_⟩
  have combined := ((powers b).mul_right u).add residue
  rw [←Nat.mul_add] at combined
  exact combined.trans (by simpa using cancel.mul_left (10^h))

/-- Isolated copies of any fixed b leave at least a fixed positive multiple
of 9 to the window exponent, already in intervals starting at 1. -/
theorem fixed_pulse_lower (b : ℕ) (hb : 0<b) :
    ∃ L : ℕ, ∀ (x : ℝ), 0 ≤ x → UnitPulses (x/b) →
      ∀ r : ℕ, 9^r ≤ (badOffsets x 1 (r+L)).card := by
  classical
  obtain ⟨K,suff⟩ := exists_clean_suffix b hb
  choose v small ok dvd using suff
  refine ⟨K+1,?_⟩
  intro x hx pulses r
  let u (i : ℕ) := 10^r+i
  let w (i : ℕ) := 10^K*u i+v (u i)
  let m (i : ℕ) := w i/b
  have recover (i : ℕ) : b*m i=w i := Nat.mul_div_cancel' (dvd _)
  have head (i : ℕ) : w i / 10^K = u i := by
    dsimp only [w]
    rw [Nat.mul_add_div (by positivity),Nat.div_eq_of_lt (small _),Nat.add_zero]
  have pos (i : ℕ) : 0<m i := by
    have u0 : 0<u i := by dsimp [u]; positivity
    have w0 : 0<w i := by dsimp [w]; positivity
    have product := recover i
    exact Nat.pos_of_ne_zero (fun zero => by simp [zero] at product; omega)
  rw [←clean_count r]
  apply card_le_card_of_injOn (fun i => m i-1)
  · intro i hi
    obtain ⟨hi,hc⟩ := mem_filter.mp hi
    have ilt := mem_range.mp hi
    have uc : clean (u i) := by simpa [u] using clean_append 1 i r ilt clean_one hc
    have wc : clean (w i) := clean_append _ _ _ (small _) uc (ok _)
    have good := (eventually_avoids_iff (x/b) (by positivity) pulses (b*m i) 7).mpr
      (by rw [recover]; exact wc)
    have bpos : (0:ℝ)<b := by exact_mod_cast hb
    have eq : ((b*m i:ℕ):ℝ)*(x/b)=(m i:ℝ)*x := by push_cast; field_simp; ring
    rw [eq] at good
    have ident : 1+(m i-1)=m i := by have := pos i; omega
    apply mem_filter.mpr
    refine ⟨mem_range.mpr ?_,by rw [ident]; exact good⟩
    have ml : m i ≤ w i := Nat.div_le_self _ _
    have wlt : w i < 10^K*(u i+1) := by
      dsimp only [w]
      rw [Nat.mul_succ]
      exact Nat.add_lt_add_left (small _) _
    have lim : u i+1 ≤ 10^r*10 := by dsimp [u]; omega
    have cap := wlt.trans_le (Nat.mul_le_mul_left _ lim)
    have target : 10^K*(10^r*10)=10^(r+(K+1)) := by rw [pow_add,pow_succ]; ring
    omega
  · intro i hi j hj eq
    change m i-1=m j-1 at eq
    have me : m i=m j := by have := pos i; have := pos j; omega
    have we : w i=w j := by rw [←recover i,←recover j,me]
    have ue := congrArg (fun a => a/10^K) we
    dsimp only at ue
    rw [head,head] at ue
    exact Nat.add_left_cancel ue

end DecimalBlocks.SparseCopies
