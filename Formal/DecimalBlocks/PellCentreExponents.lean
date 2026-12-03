import Mathlib.Tactic

namespace DecimalBlocks.PellCentreExponents

open Finset

private theorem ten_factor_unique {a b : ℕ} {u v : ℤ}
    (h : (10:ℤ)^a * u = 10^b * v) (hu : ¬ (10:ℤ) ∣ u) (hv : ¬ (10:ℤ) ∣ v) : a=b := by
  have order {a b : ℕ} {u v : ℤ} (h : (10:ℤ)^a*u=10^b*v)
      (hu : ¬ (10:ℤ) ∣ u) : ¬ a < b := by
    intro hab
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (show a+1 ≤ b by omega)
    have eq : (10:ℤ)^a*u = 10^a*(10*(10^d*v)) := by
      rw [h, pow_add, pow_succ]; ring
    have c := mul_left_cancel₀ (by positivity : (10:ℤ)^a≠0) eq
    exact hu ⟨_,c⟩
  have := order h hu
  have := order h.symm hv
  omega

private theorem high_factor {b : ℤ} {i k t : ℕ} (hit : b=(k:ℤ)*10^t-10^i) (high : i < t) :
    ∃ z : ℤ, b=10^i*z ∧ ¬ (10:ℤ) ∣ z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ t by omega)
  refine ⟨10*((k:ℤ)*10^d)-1,?_,?_⟩
  · rw [hit,pow_add,pow_succ]; ring
  · intro h
    obtain ⟨w,hw⟩ := h
    omega

private theorem low_factor {b : ℤ} {i k t : ℕ} (hit : b=(k:ℤ)*10^t-10^i)
    (cop : ¬ 10 ∣ k) (low : t < i) : ∃ z : ℤ, b=10^t*z ∧ ¬ (10:ℤ) ∣ z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show t+1 ≤ i by omega)
  refine ⟨(k:ℤ)-10*10^d,?_,?_⟩
  · rw [hit,pow_add,pow_succ]; ring
  · intro h
    obtain ⟨w,hw⟩ := h
    have hz : (10:ℤ) ∣ (k:ℤ) := ⟨10^d+w,by linarith⟩
    exact cop (by exact_mod_cast hz)

private theorem count_interval {s : Finset ℕ} {l : ℕ}
    (bound : ∀ i ∈ s, ∀ j ∈ s, i ≤ j → j < i+l) : s.card ≤ l := by
  rcases s.eq_empty_or_nonempty with rfl | hn
  · simp
  let a := s.min' hn
  have sub : s ⊆ Ico a (a+l) := by
    intro j hj
    have le := s.min'_le j hj
    exact mem_Ico.mpr ⟨le,bound a (s.min'_mem hn) j hj le⟩
  simpa using card_le_card sub

/-- Bound on the number of different early exponents i. The witnesses k and t
may vary freely with i; the same signed nonzero integer b is used throughout. -/
theorem count {b : ℤ} {K l : ℕ} (hb : b≠0) (size : K < 10^l) (s : Finset ℕ)
    (k t : ℕ → ℕ) (pos : ∀ i∈s, 0 < k i) (small : ∀ i∈s, k i ≤ K)
    (cop : ∀ i∈s, ¬ 10 ∣ k i) (hit : ∀ i∈s, b=(k i:ℤ)*10^(t i)-10^i) : s.card ≤ 2*l+1 := by
  classical
  let high := s.filter (fun i => i < t i)
  let diag := s.filter (fun i => i=t i)
  let low := s.filter (fun i => t i < i)
  have highCount : high.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,hit'⟩ := mem_filter.mp hi
    obtain ⟨hj,hjt'⟩ := mem_filter.mp hj
    obtain ⟨a,ea,na⟩ := high_factor (hit i hi) hit'
    obtain ⟨c,ec,nc⟩ := high_factor (hit j hj) hjt'
    exact ten_factor_unique (ea.symm.trans ec) na nc
  have diagCount : diag.card ≤ l := by
    apply count_interval
    intro i hi j hj hij
    obtain ⟨hi,ti⟩ := mem_filter.mp hi
    obtain ⟨hj,tj⟩ := mem_filter.mp hj
    have ei := hit i hi
    have ej := hit j hj
    rw [← ti] at ei
    rw [← tj] at ej
    have kj : 2 ≤ k j := by
      have hp := pos j hj
      by_contra! h
      have one : k j=1 := by omega
      simp [one] at ej
      exact hb ej
    have lower : (10:ℤ)^j ≤ b := by
      rw [ej]
      have two : (2:ℤ) ≤ k j := by exact_mod_cast kj
      nlinarith [mul_le_mul_of_nonneg_right two (by positivity : 0 ≤ (10:ℤ)^j)]
    have upper : b < (10:ℤ)^(i+l) := by
      have ks : (k i:ℤ) < (10:ℤ)^l := by exact_mod_cast (small i hi).trans_lt size
      rw [ei,pow_add]
      nlinarith [mul_lt_mul_of_pos_right ks (by positivity : 0 < (10:ℤ)^i)]
    by_contra! h
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 10) h]
  have lowCount : low.card ≤ l := by
    apply count_interval
    intro i hi j hj hij
    obtain ⟨hi,ti⟩ := mem_filter.mp hi
    obtain ⟨hj,tj⟩ := mem_filter.mp hj
    obtain ⟨a,ea,na⟩ := low_factor (hit i hi) (cop i hi) ti
    obtain ⟨c,ec,nc⟩ := low_factor (hit j hj) (cop j hj) tj
    have tt := ten_factor_unique (ea.symm.trans ec) na nc
    have ei := hit i hi
    have ej := hit j hj
    rw [← tt] at ej
    have kl : (k j:ℤ) < (10:ℤ)^l := by exact_mod_cast (small j hj).trans_lt size
    have delta : (10:ℤ)^j - 10^i < 10^(t i+l) := by
      rw [pow_add]
      have ki : (0:ℤ) ≤ k i := by positivity
      have tpos : (0:ℤ) < 10^(t i) := by positivity
      nlinarith [mul_lt_mul_of_pos_right kl tpos, mul_nonneg ki tpos.le]
    have lp : 0 < l := by
      have p := (pos i hi).trans_le (small i hi)
      by_contra! h
      have : l=0 := by omega
      simp [this] at size
      omega
    by_contra! h
    have big : (10:ℤ)^(t i+l+1) ≤ 10^j := pow_le_pow_right₀ (by norm_num) (by omega)
    have next : (10:ℤ)^(i+1) ≤ 10^j := pow_le_pow_right₀ (by norm_num) (by omega)
    rw [pow_succ] at big next
    linarith [show (0:ℤ) < 10^j by positivity]
  have cover : s ⊆ (high ∪ diag) ∪ low := by
    intro i hi
    simp only [high,diag,low,mem_union,mem_filter,hi,true_and]
    omega
  have cu := card_union_le (high ∪ diag) low
  have cd := card_union_le high diag
  have cs := card_le_card cover
  omega


private theorem high_factor_signed {b a q : ℤ} {i w : ℕ} (hit : b=a*10^w-q*10^i)
    (hq : ¬ (10:ℤ) ∣ q) (high : i < w) : ∃ z : ℤ, b=10^i*z ∧ ¬ (10:ℤ) ∣ z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show i+1 ≤ w by omega)
  refine ⟨10*(a*10^d)-q,?_,?_⟩
  · rw [hit,pow_add,pow_succ]; ring
  · rintro ⟨r,hr⟩
    exact hq ⟨a*10^d-r, by linarith⟩

private theorem low_factor_signed {b a q : ℤ} {i w : ℕ} (hit : b=a*10^w-q*10^i)
    (ha : ¬ (10:ℤ) ∣ a) (low : w < i) : ∃ z : ℤ, b=10^w*z ∧ ¬ (10:ℤ) ∣ z := by
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show w+1 ≤ i by omega)
  refine ⟨a-10*(q*10^d),?_,?_⟩
  · rw [hit,pow_add,pow_succ]; ring
  · rintro ⟨r,hr⟩
    exact ha ⟨q*10^d+r, by linarith⟩

/-- Signed variable coefficients, including independently selected second
coefficients q. A common nonzero b still allows at most 2 l + 1 early
exponents when twice the coefficient bound is below 10^l. -/
theorem general_count {b B : ℤ} {l : ℕ} (hb : b≠0) (size : 2*B < 10^l)
    (s : Finset ℕ) (a q : ℕ → ℤ) (w : ℕ → ℕ) (apos : ∀ i∈s, |a i| ≤ B)
    (qpos : ∀ i∈s, 0 < q i) (qsmall : ∀ i∈s, q i ≤ B)
    (an : ∀ i∈s, ¬ (10:ℤ) ∣ a i) (qn : ∀ i∈s, ¬ (10:ℤ) ∣ q i)
    (hit : ∀ i∈s, b=a i*10^(w i)-q i*10^i) : s.card ≤ 2*l+1 := by
  classical
  let high := s.filter (fun i => i < w i)
  let diag := s.filter (fun i => i=w i)
  let low := s.filter (fun i => w i < i)
  have highCount : high.card ≤ 1 := by
    apply card_le_one.mpr
    intro i hi j hj
    obtain ⟨hi,iw⟩ := mem_filter.mp hi
    obtain ⟨hj,jw⟩ := mem_filter.mp hj
    obtain ⟨u,eu,nu⟩ := high_factor_signed (hit i hi) (qn i hi) iw
    obtain ⟨v,ev,nv⟩ := high_factor_signed (hit j hj) (qn j hj) jw
    exact ten_factor_unique (eu.symm.trans ev) nu nv
  have diagCount : diag.card ≤ l := by
    apply count_interval
    intro i hi j hj _hij
    obtain ⟨hi,iw⟩ := mem_filter.mp hi
    obtain ⟨hj,jw⟩ := mem_filter.mp hj
    have eq (j : ℕ) (hj : j∈s) (jw : j=w j) : |b| = |a j-q j| * 10^j := by
      rw [hit j hj,← jw,← sub_mul,abs_mul,abs_of_nonneg (by positivity : 0 ≤ (10:ℤ)^j)]
    have lower : (10:ℤ)^j ≤ |b| := by
      rw [eq j hj jw]
      have nz : a j-q j ≠ 0 := by
        intro zero
        apply hb
        rw [hit j hj,← jw,← sub_mul,zero,zero_mul]
      have one : (1:ℤ) ≤ |a j-q j| := by have := abs_pos.mpr nz; omega
      simpa using mul_le_mul_of_nonneg_right one (by positivity : 0 ≤ (10:ℤ)^j)
    have two : |a i-q i| ≤ 2*B := calc
      _ ≤ |a i| + |q i| := abs_sub _ _
      _ ≤ _ := by rw [abs_of_nonneg (qpos i hi).le]; linarith [apos i hi,qsmall i hi]
    have upper : |b| < (10:ℤ)^(i+l) := by
      rw [eq i hi iw,pow_add,mul_comm ((10:ℤ)^i)]
      exact mul_lt_mul_of_pos_right (two.trans_lt size) (by positivity)
    by_contra! h
    linarith [pow_le_pow_right₀ (by norm_num : (1:ℤ) ≤ 10) h]
  have lowCount : low.card ≤ l := by
    apply count_interval
    intro i hi j hj _hij
    obtain ⟨hi,iw⟩ := mem_filter.mp hi
    obtain ⟨hj,jw⟩ := mem_filter.mp hj
    obtain ⟨u,eu,nu⟩ := low_factor_signed (hit i hi) (an i hi) iw
    obtain ⟨v,ev,nv⟩ := low_factor_signed (hit j hj) (an j hj) jw
    have ww := ten_factor_unique (eu.symm.trans ev) nu nv
    have ei := hit i hi
    have ej := hit j hj
    rw [← ww] at ej
    have ti : (0:ℤ) ≤ 10^i := by positivity
    have tj : (0:ℤ) ≤ 10^j := by positivity
    have tw : (0:ℤ) ≤ 10^(w i) := by positivity
    have bp := (qpos i hi).le.trans (qsmall i hi)
    have decay : 2*(10:ℤ)^(w i) ≤ 10^i := by
      have h : (10:ℤ)^(w i+1) ≤ 10^i := pow_le_pow_right₀ (by norm_num) iw
      rw [pow_succ] at h
      linarith
    have diff : a j-a i ≤ 2*B := by
      have hj' := (abs_le.mp (apos j hj)).2
      have hi' := (abs_le.mp (apos i hi)).1
      linarith
    have lower : (10:ℤ)^j ≤ q j*10^j := by
      have one : (1:ℤ) ≤ q j := qpos j hj
      simpa using mul_le_mul_of_nonneg_right one tj
    have upper : (10:ℤ)^j ≤ 2*B*10^i := by
      nlinarith [mul_le_mul_of_nonneg_right diff tw,
        mul_le_mul_of_nonneg_right (qsmall i hi) ti, mul_le_mul_of_nonneg_left decay bp]
    have strict := mul_lt_mul_of_pos_right size (by positivity : 0 < (10:ℤ)^i)
    by_contra! h
    have big : (10:ℤ)^(i+l) ≤ 10^j := pow_le_pow_right₀ (by norm_num) h
    rw [pow_add] at big
    nlinarith
  have cover : s ⊆ (high ∪ diag) ∪ low := by
    intro i hi
    simp only [high,diag,low,mem_union,mem_filter,hi,true_and]
    omega
  have cu := card_union_le (high ∪ diag) low
  have cd := card_union_le high diag
  have cs := card_le_card cover
  omega

end DecimalBlocks.PellCentreExponents
