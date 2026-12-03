import DecimalBlocks.PrimeWindowHalfDen
import DecimalBlocks.PrimeWindowPeriodPacking

namespace DecimalBlocks.PrimeWindowRampSieve

/-- Subtracting the linear term of the binomial leaves an integral multiple
of the square, uniformly in the arbitrary nonnegative exponent. -/
theorem binomial_remainder (u : ℤ) (n : ℕ) :
    u^2 ∣ (1+u)^n-1-(n:ℤ)*u := by
  induction n with
  | zero => simp
  | succ n ih =>
    obtain ⟨k,hk⟩ := ih
    refine ⟨k*(1+u)+(n:ℤ), ?_⟩
    rw [pow_succ, Nat.cast_succ]
    linear_combination (1+u)*hk

/-- Linearizing the shift in a rational phase preserves the error to an
integer, not just its order of magnitude. -/
theorem linearized_witness (u a b c : ℤ) (hb : b ≠ 0) (flat : b ∣ u^2) (n : ℕ) :
    ∃ m : ℤ, (n:ℝ)*u*((a:ℝ)/b)-m =
        ((1+(u:ℝ))^n-1)*((a:ℝ)/b)-c := by
  obtain ⟨k,hk⟩ := flat.trans (binomial_remainder u n)
  refine ⟨c-k*a, ?_⟩
  have hreal : (1+(u:ℝ))^n-1-(n:ℝ)*u = (b:ℝ)*k := by exact_mod_cast hk
  have bne : (b:ℝ) ≠ 0 := by exact_mod_cast hb
  push_cast
  field_simp
  linear_combination -(a:ℝ)*hreal

/-- Two sufficiently accurate integer witnesses determine the same rational
number. The error budget depends on the sum of the two heights. -/
theorem common_fraction {f g : ℕ} {a b : ℤ} {x ε : ℝ}
    (ha : |(f:ℝ)*x-a| ≤ ε) (hb : |(g:ℝ)*x-b| ≤ ε)
    (small : ((f:ℝ)+g)*ε < 1) : (g:ℤ)*a=(f:ℤ)*b := by
  have hreal : |(g:ℝ)*a-(f:ℝ)*b| < 1 := calc
    |(g:ℝ)*a-(f:ℝ)*b| = |(f:ℝ)*((g:ℝ)*x-b)-(g:ℝ)*((f:ℝ)*x-a)| := by congr 1; ring
    _ ≤ |(f:ℝ)*((g:ℝ)*x-b)| + |(g:ℝ)*((f:ℝ)*x-a)| := abs_sub _ _
    _ ≤ (f:ℝ)*ε+(g:ℝ)*ε := by
      simp only [abs_mul, Nat.abs_cast]
      exact add_le_add (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg f))
        (mul_le_mul_of_nonneg_left ha (Nat.cast_nonneg g))
    _ < 1 := by simpa [add_mul] using small
  have hz : |(g:ℤ)*a-(f:ℤ)*b| < 1 := by exact_mod_cast hreal
  have zero := abs_nonneg ((g:ℤ)*a-(f:ℤ)*b)
  have eq : |(g:ℤ)*a-(f:ℤ)*b| = 0 := by omega
  exact sub_eq_zero.mp (abs_eq_zero.mp eq)

/-- On two different prime strides, a shared reduced denominator divides
both short labels. -/
theorem divide_both_labels {d q q' v w : ℕ} (pq : q.Prime) (pq' : q'.Prime)
    (apart : q ≠ q') (hv : 0 < v) (hw : 0 < w) (vsmall : v < q') (wsmall : w < q)
    (first : d ∣ q*v) (second : d ∣ q'*w) : d ∣ v ∧ d ∣ w := by
  have nq : ¬q ∣ d := by
    intro bad
    rcases pq.dvd_mul.mp (bad.trans second) with h | h
    · exact apart ((Nat.prime_dvd_prime_iff_eq pq pq').mp h)
    · exact (not_le_of_gt wsmall) (Nat.le_of_dvd hw h)
  have nq' : ¬q' ∣ d := by
    intro bad
    rcases pq'.dvd_mul.mp (bad.trans first) with h | h
    · exact apart ((Nat.prime_dvd_prime_iff_eq pq' pq).mp h).symm
    · exact (not_le_of_gt vsmall) (Nat.le_of_dvd hv h)
  exact ⟨(pq.coprime_iff_not_dvd.mpr nq).symm.dvd_of_dvd_mul_left first,
    (pq'.coprime_iff_not_dvd.mpr nq').symm.dvd_of_dvd_mul_left second⟩

/-- Fractions with a strictly larger reduced denominator cannot coincide. -/
theorem larger_reduced_distinct {den d : ℕ} {A c : ℤ} (hd : 0 < d)
    (large : d < den) (reduced : IsCoprime (den:ℤ) A) : A*(d:ℤ) ≠ c*(den:ℤ) := by
  intro same
  have raw : (den:ℤ) ∣ A*(d:ℤ) := ⟨c, by simpa [mul_comm] using same⟩
  have dv : den ∣ d := by exact_mod_cast reduced.dvd_of_dvd_mul_left raw
  exact (not_le_of_gt large) (Nat.le_of_dvd hd dv)

/-- In the distinct case, even one of the two shared approximations forces
a large original denominator. Its numerator is represented in the reduced
common fraction c/d, and d divides v. -/
theorem denominator_height {den d q v N : ℕ} {A c : ℤ}
    (hden : 0 < den) (hd : 0 < d) (hq : 0 < q) (hv : 0 < v) (hN : 0 < N)
    (divides : d ∣ v) (different : A*(d:ℤ) ≠ c*(den:ℤ))
    (error : |((A:ℝ)/den-c/d)| ≤ 4/((N:ℝ)*q*v)) :
    (N:ℝ)*q ≤ 4*den := by
  have hdenr : 0 < (den:ℝ) := by exact_mod_cast hden
  have hdr : 0 < (d:ℝ) := by exact_mod_cast hd
  have positive : 0 < (N:ℝ)*q*v := by positivity
  have nz : A*(d:ℤ)-c*(den:ℤ) ≠ 0 := sub_ne_zero.mpr different
  have one : (1:ℤ) ≤ |A*(d:ℤ)-c*(den:ℤ)| := by
    have hh := abs_pos.mpr nz
    omega
  have oner : (1:ℝ) ≤ |(A:ℝ)*d-c*den| := by exact_mod_cast one
  have hmesh : 1/((den:ℝ)*d) ≤ |((A:ℝ)/den-c/d)| := by
    rw [div_sub_div _ _ hdenr.ne' hdr.ne',abs_div,abs_of_pos (mul_pos hdenr hdr)]
    apply div_le_div_of_nonneg_right _ (mul_pos hdenr hdr).le
    simpa [mul_comm (den:ℝ) (c:ℝ)] using oner
  have hcross := (div_le_div_iff₀ (mul_pos hdenr hdr) positive).mp (hmesh.trans error)
  have dvr : (d:ℝ) ≤ v := by exact_mod_cast Nat.le_of_dvd hv divides
  have hpos : 0 ≤ (N:ℝ)*q := by positivity
  have lower := mul_le_mul_of_nonneg_left dvr hpos
  apply (mul_le_mul_right hdr).mp
  nlinarith only [lower, hcross]

/-- A second hit in one source class inherits the common endpoint fraction.
This uses an ordinary short-interval separation on the variable q*x. -/
theorem exact_label_cross {w d q : ℕ} {x ε : ℝ} {m c : ℤ}
    (row : |(w:ℝ)*((q:ℝ)*x)-m| ≤ ε)
    (anchor : |(d:ℝ)*((q:ℝ)*x)-(q:ℤ)*c| ≤ ε)
    (small : ((w:ℝ)+d)*ε < 1) :
    (d:ℤ)*m = (w:ℤ)*((q:ℤ)*c) := by
  apply common_fraction (x := (q:ℝ)*x) row _ small
  simpa using anchor

/-- Coprimality of the common numerator times the stride puts all other
actual labels in a single residue class. -/
theorem common_class {w d q : ℕ} {m c : ℤ}
    (cop : IsCoprime (d:ℤ) ((q:ℤ)*c)) (same : (d:ℤ)*m = (w:ℤ)*((q:ℤ)*c)) :
    d ∣ w := by
  have modw : (d:ℤ) ∣ ((q:ℤ)*c)*w := ⟨m, by simpa [mul_comm] using same.symm⟩
  exact_mod_cast cop.dvd_of_dvd_mul_left modw

/-- Within a fixed congruence class the linear drift restricts the complete
width of the source table, including rows outside the original short pair. -/
theorem label_span {den d q w N : ℕ} {u : ℝ}
    (hden : 0 < den) (hd : 0 < d) (hN : 0 < N)
    (lower : 1/((den:ℝ)*d) ≤ |u|)
    (row : |((q:ℝ)*w)*u| ≤ 4/N) :
    (N:ℝ)*q*w ≤ 4*den*d := by
  have base : 0 < (den:ℝ)*d := by positivity
  have npos : 0 < (N:ℝ) := by exact_mod_cast hN
  have pos : 0 ≤ (q:ℝ)*w := by positivity
  rw [abs_mul, abs_of_nonneg pos] at row
  have near := (mul_le_mul_of_nonneg_left lower pos).trans row
  rw [mul_one_div] at near
  have bound := (div_le_div_iff₀ base npos).mp near
  linarith only [show (N:ℝ)*q*w = ((q:ℝ)*w)*N by ring,
    show 4*(den:ℝ)*d = 4*((den:ℝ)*d) by ring, bound]

/-- An ordered source class with m+1 entries has at most
1+4*den/(N*q) entries once distinct prime strides meet at the endpoint.
The hypotheses are the adjacent divisibilities and endpoint width furnished
by the preceding arithmetic lemmas. -/
theorem source_table_capacity (n : ℕ → ℕ) {m d N q den : ℕ}
    (hd : 0 < d) (hn : 0 < N) (hq : 0 < q)
    (increasing : ∀ j < m, n j < n (j+1))
    (divides : ∀ j < m, d ∣ n (j+1) - n j)
    (width : (N:ℝ)*q*(n m - n 0 : ℕ) ≤ 4*den*d) :
    (m:ℝ)+1 ≤ 1+4*den/((N:ℝ)*q) := by
  have budget := PrimeWindowPeriodPacking.divisible_gaps_bound n m d
    (Finset.range m) increasing (fun _ h => h) (fun j hj => divides j (Finset.mem_range.mp hj))
  have gap : m*d ≤ n m - n 0 := by simpa using budget
  have gapR : (m:ℝ)*d ≤ (n m - n 0 : ℕ) := by exact_mod_cast gap
  have mult := (mul_le_mul_of_nonneg_left gapR (show 0 ≤ (N:ℝ)*q by positivity)).trans width
  have clip : (m:ℝ)*((N:ℝ)*q) ≤ 4*den := by
    apply (mul_le_mul_right (show 0 < (d:ℝ) by exact_mod_cast hd)).mp
    convert mult using 1
    ring
  have := (le_div_iff₀ (show 0 < (N:ℝ)*q by positivity)).mpr clip
  linarith

/-- Rows are triples (q,i,t) with physical endpoint i+qt.  A local
removal budget is charged once per (q,i); an endpoint supporting one stride
still supports as many retained rows as there are distinct labels. -/
theorem global_row_count {N budget : ℕ} (strides labels : Finset ℕ)
    (rows kept : Finset (ℕ × ℕ × ℕ)) (subset : kept ⊆ rows)
    (region : ∀ x ∈ rows, x.1 ∈ strides ∧ x.2.1+x.1*x.2.2 < N ∧ x.2.2 ∈ labels)
    (perSource : ∀ q ∈ strides, ∀ i < N,
      ((rows \ kept).filter (fun x => (x.1,x.2.1) = (q,i))).card ≤ budget)
    (oneStride : ∀ x ∈ kept, ∀ y ∈ kept,
      x.2.1+x.1*x.2.2 = y.2.1+y.1*y.2.2 → x.1 = y.1) :
    rows.card ≤ strides.card*N*budget + N*labels.card := by
  classical
  let source (x : ℕ × ℕ × ℕ) := (x.1,x.2.1)
  let sources := strides.product (Finset.range N)
  have inside : (↑(rows \ kept) : Set _).MapsTo source sources := by
    intro x hx
    obtain ⟨hq,hE,_⟩ := region x (Finset.mem_sdiff.mp hx).1
    exact Finset.mem_product.mpr ⟨hq,Finset.mem_range.mpr
      (lt_of_le_of_lt (Nat.le_add_right x.2.1 _) hE)⟩
  have removed : (rows \ kept).card ≤ strides.card*N*budget := calc
    _ = ∑ b ∈ sources, ((rows \ kept).filter (fun x => source x = b)).card :=
      Finset.card_eq_sum_card_fiberwise inside
    _ ≤ ∑ _b ∈ sources, budget := by
      apply Finset.sum_le_sum
      rintro ⟨q,i⟩ hi
      obtain ⟨hq,hi⟩ := Finset.mem_product.mp hi
      exact perSource q hq i (Finset.mem_range.mp hi)
    _ = _ := by simp [sources]
  let key (x : ℕ × ℕ × ℕ) := (x.2.1+x.1*x.2.2,x.2.2)
  let endpoints := (Finset.range N).product labels
  have lands : ∀ x ∈ kept, key x ∈ endpoints := by
    intro x hx
    obtain ⟨_,hE,ht⟩ := region x (subset hx)
    exact Finset.mem_product.mpr ⟨Finset.mem_range.mpr hE,ht⟩
  have inject : (kept : Set _).InjOn key := by
    rintro ⟨q,i,t⟩ hx ⟨q',i',t'⟩ hy same
    have hE : i+q*t = i'+q'*t' := congrArg Prod.fst same
    have ht : t = t' := congrArg Prod.snd same
    have hq : q = q' := oneStride _ hx _ hy hE
    subst q'
    subst t'
    have hi : i = i' := Nat.add_right_cancel hE
    subst i'
    rfl
  have survivors : kept.card ≤ N*labels.card := by
    simpa [endpoints] using Finset.card_le_card_of_injOn key lands inject
  rw [← Finset.card_sdiff_add_card_eq_card subset]
  exact Nat.add_le_add removed survivors

/-- For the decimal table, labels are precisely the allowed integers
1 ≤ t < r. The multiplicity in the aggregate bound is therefore r-1. -/
theorem global_decimal_row_count {N r budget : ℕ} (strides : Finset ℕ)
    (rows kept : Finset (ℕ × ℕ × ℕ)) (subset : kept ⊆ rows)
    (region : ∀ x ∈ rows, x.1 ∈ strides ∧ x.2.1+x.1*x.2.2 < N ∧
      1 ≤ x.2.2 ∧ x.2.2 < r)
    (perSource : ∀ q ∈ strides, ∀ i < N,
      ((rows \ kept).filter (fun x => (x.1,x.2.1) = (q,i))).card ≤ budget)
    (oneStride : ∀ x ∈ kept, ∀ y ∈ kept,
      x.2.1+x.1*x.2.2 = y.2.1+y.1*y.2.2 → x.1 = y.1) :
    rows.card ≤ strides.card*N*budget + N*(r-1) := by
  have inside : ∀ x ∈ rows, x.1 ∈ strides ∧ x.2.1+x.1*x.2.2 < N ∧
      x.2.2 ∈ Finset.Ico 1 r := by
    intro x hx
    obtain ⟨hq,hE,hlo,hhi⟩ := region x hx
    exact ⟨hq,hE,Finset.mem_Ico.mpr ⟨hlo,hhi⟩⟩
  simpa using global_row_count strides (Finset.Ico 1 r) rows kept subset inside perSource oneStride

end DecimalBlocks.PrimeWindowRampSieve
