import DecimalBlocks.PrimeStrideMomentBox

namespace DecimalBlocks.UniformDiophantineTuple

open Finset

/-- A vector of `d` signed linear forms has a nonzero integer relation in
`[-U,U]^m` under the exact positive-box volume inequality. Each score
uses its own affine reflection for negative coefficients, but the same
difference of two domain points annihilates every form. -/
theorem simultaneous_box {d m U A : ℕ} (a : Fin d → Fin m → ℤ)
    (cap : ∀ l i, |a l i| ≤ (A:ℤ))
    (more : (m*A*U+1)^d < (U+1)^m) :
    ∃ n : Fin m → ℤ, n ≠ 0 ∧ (∀ i, |n i| ≤ (U:ℤ)) ∧
      ∀ l, ∑ i, a l i*n i = 0 := by
  classical
  let reflected (l : Fin d) (v : Fin m → Fin (U+1)) (i : Fin m) : ℕ :=
    if 0 ≤ a l i then (v i).val else U-(v i).val
  let score (l : Fin d) (v : Fin m → Fin (U+1)) : ℕ :=
    ∑ i, (a l i).natAbs * reflected l v i
  have bound (l : Fin d) (v : Fin m → Fin (U+1)) : score l v ≤ m*A*U := by
    calc
      _ ≤ ∑ _ : Fin m, A*U := by
        apply sum_le_sum
        intro i _
        apply Nat.mul_le_mul
        · exact_mod_cast (show ((a l i).natAbs : ℤ) ≤ A by rw [Int.natCast_natAbs]; exact cap l i)
        · dsimp [reflected]
          split_ifs
          · exact Nat.lt_succ_iff.mp (v i).isLt
          · exact Nat.sub_le _ _
      _ = _ := by simp [Nat.mul_assoc]
  let bucket (v : Fin m → Fin (U+1)) (l : Fin d) : Fin (m*A*U+1) :=
    ⟨score l v, Nat.lt_succ_of_le (bound l v)⟩
  obtain ⟨v,w,ne,same⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket (by simpa using more)
  let n (i : Fin m) : ℤ := ((v i).val:ℤ)-(w i).val
  refine ⟨n, ?_, ?_, ?_⟩
  · intro h
    apply ne
    funext i
    apply Fin.ext
    have hi : n i=0 := congrFun h i
    dsimp [n] at hi
    omega
  · intro i
    have := (v i).isLt
    have := (w i).isLt
    simp only [n,abs_le]
    omega
  · intro l
    have eq : score l v = score l w := congrArg Fin.val (congrFun same l)
    have term (i : Fin m) : a l i*n i = (a l i).natAbs * (reflected l v i:ℤ) -
        (a l i).natAbs * (reflected l w i:ℤ) := by
      dsimp only [n, reflected]
      rw [Int.natCast_natAbs]
      by_cases pos : 0 ≤ a l i
      · simp only [if_pos pos,abs_of_nonneg pos]; ring
      · simp only [if_neg pos,abs_of_neg (lt_of_not_ge pos),
          Nat.cast_sub (Nat.lt_succ_iff.mp (v i).isLt),
          Nat.cast_sub (Nat.lt_succ_iff.mp (w i).isLt)]
        ring
    simp_rw [term,sum_sub_distrib]
    apply sub_eq_zero.mpr
    dsimp [score] at eq
    exact_mod_cast eq

/-- Integer moments of the denominator vectors. -/
def moment {m d : ℕ} (n t : Fin m → ℤ) (u : Fin m → Fin d → ℤ)
    (j : ℕ) (l : Fin d) : ℤ := ∑ i, n i*t i^j*u i l

/-- The error in testing the scalar product with the translated vector
`x - t_i α`. -/
noncomputable def error {m d : ℕ} (t p : Fin m → ℤ) (u : Fin m → Fin d → ℤ)
    (x α : Fin d → ℝ) (i : Fin m) : ℝ :=
  p i - ∑ l, (u i l:ℝ)*(x l-(t i:ℝ)*α l)

/-- Before eliminating the moving vector, identify its coefficient and
that of the fixed vector with consecutive integer moments. -/
theorem error_identity {m d : ℕ} (n t p : Fin m → ℤ) (u : Fin m → Fin d → ℤ)
    (x α : Fin d → ℝ) (j : ℕ) :
    ∑ i, ((n i:ℝ)*(t i:ℝ)^j)*error t p u x α i =
      ((∑ i, n i*t i^j*p i : ℤ):ℝ) -
      (∑ l, x l*(moment n t u j l:ℝ)) + ∑ l, α l*(moment n t u (j+1) l:ℝ) := by
  simp only [error,moment,Int.cast_sum,Int.cast_mul,Int.cast_pow,mul_sub,Finset.mul_sum,
    Finset.sum_sub_distrib]
  rw [Finset.sum_comm (f:=fun l i => x l * _),Finset.sum_comm (f:=fun l i => α l * _)]
  have inner (i : Fin m) :
      ∑ l, (n i:ℝ)*(t i:ℝ)^j*((u i l:ℝ)*x l) =
      ∑ l, x l*((n i:ℝ)*(t i:ℝ)^j*(u i l:ℝ)) := by
    apply sum_congr rfl; intro l _; ring
  have next (i : Fin m) :
      ∑ l, (n i:ℝ)*(t i:ℝ)^j*((u i l:ℝ)*((t i:ℝ)*α l)) =
      ∑ l, α l*((n i:ℝ)*(t i:ℝ)^(j+1)*(u i l:ℝ)) := by
    apply sum_congr rfl; intro l _; rw [pow_succ]; ring
  simp_rw [inner,next]
  ring

/-- A nonzero relation has a first nonzero vector moment below `m`.
Apply Vandermonde to a component containing a nonzero relation entry. -/
theorem first_nonzero_moment {m d : ℕ} (n t : Fin m → ℤ) (u : Fin m → Fin d → ℤ)
    (distinct : Function.Injective t) (nonzero : n ≠ 0) (row : ∀ i, u i ≠ 0)
    (atZero : moment n t u 0 = 0) :
    ∃ j, j+1 < m ∧ moment n t u j = 0 ∧ moment n t u (j+1) ≠ 0 := by
  classical
  obtain ⟨i,hi⟩ : ∃ i, n i ≠ 0 := by
    by_contra! h; exact nonzero (funext h)
  obtain ⟨l,hl⟩ : ∃ l, u i l ≠ 0 := by
    by_contra! h; exact row i (funext h)
  let coeff (v : Fin m) := n v*u v l
  have coeffNZ : coeff ≠ 0 := fun h => mul_ne_zero hi hl (congrFun h i)
  obtain ⟨v,hv⟩ := PrimeStrideMomentBox.exists_nonzero_moment t coeff distinct coeffNZ
  have witness : moment n t u v.val ≠ 0 := by
    intro h
    apply hv
    have zero := congrFun h l
    simpa [moment,coeff,mul_right_comm] using zero
  let P (v : ℕ) := moment n t u v ≠ 0
  have ex : ∃ v, P v := ⟨_,witness⟩
  let a := Nat.find ex
  have wa : P a := Nat.find_spec ex
  have ab : a ≤ v.val := Nat.find_min' ex witness
  have nz : a ≠ 0 := by intro h; exact wa (h ▸ atZero)
  have upper := v.isLt
  obtain ⟨j,hj⟩ : ∃ j, a=j+1 := ⟨a-1,by omega⟩
  have before : ¬P j := Nat.find_min ex (show j < a by omega)
  exact ⟨j,by omega,not_not.mp before,hj ▸ wa⟩

/-- Bound the size of the Diophantine vector presented to the fixed
shift, coordinate by coordinate; this uses the sup-norm convention. -/
theorem moment_cap {m d j : ℕ} (n t : Fin m → ℤ) (u : Fin m → Fin d → ℤ)
    {U S V : ℝ} (nn : ∀ i, |(n i:ℝ)| ≤ U) (tt : ∀ i, |(t i:ℝ)^j| ≤ S)
    (uu : ∀ i l, |(u i l:ℝ)| ≤ V) (u0 : 0 ≤ U) (s0 : 0 ≤ S) (l : Fin d) :
    |(moment n t u j l:ℝ)| ≤ (m:ℝ)*U*S*V := by
  unfold moment
  push_cast
  calc
    _ ≤ ∑ i, |(n i:ℝ)*(t i:ℝ)^j*(u i l:ℝ)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, U*S*V := by
      apply sum_le_sum
      intro i _
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (nn i) (tt i) (abs_nonneg _) u0) (uu i l)
        (abs_nonneg _) (mul_nonneg u0 s0)
    _ = _ := by simp; ring

/-- A vanishing moment removes the moving vector exactly, and bounds the
remaining linear form by the sum of the observed errors. -/
theorem eliminate {m d j : ℕ} (n t p : Fin m → ℤ) (u : Fin m → Fin d → ℤ)
    (x α : Fin d → ℝ) {U V E : ℝ} (nn : ∀ i, |(n i:ℝ)| ≤ U)
    (tt : ∀ i, |(t i:ℝ)^j| ≤ V) (err : ∀ i, |error t p u x α i| ≤ E)
    (u0 : 0 ≤ U) (v0 : 0 ≤ V) (hz : moment n t u j = 0) :
    ∃ a : ℤ, |(a:ℝ) + ∑ l, α l*(moment n t u (j+1) l:ℝ)| ≤ (m:ℝ)*U*V*E := by
  refine ⟨∑ i, n i*t i^j*p i, ?_⟩
  have id := error_identity n t p u x α j
  simp only [hz,Pi.zero_apply,Int.cast_zero,mul_zero,sum_const_zero,sub_zero] at id
  rw [←id]
  calc
    _ ≤ ∑ i, |((n i:ℝ)*(t i:ℝ)^j)*error t p u x α i| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ _i : Fin m, U*V*E := by
      apply sum_le_sum
      intro i _
      simp only [abs_mul]
      exact mul_le_mul (mul_le_mul (nn i) (tt i) (abs_nonneg _) u0) (err i)
        (abs_nonneg _) (mul_nonneg u0 v0)
    _ = _ := by simp; ring

/-- Simultaneous short approximations at every shift force one bounded
nonzero integer linear form at α to be small. All finite parameters,
including the dimension in the pigeonhole volume, are explicit. -/
theorem finite_tuple {m d U S T : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    (t p : Fin m → ℤ) (u : Fin m → Fin d → ℤ) (x α : Fin d → ℝ)
    (distinct : Function.Injective t) (row : ∀ i, u i ≠ 0)
    (cap : ∀ i l, |u i l| ≤ (S:ℤ)) (nodes : ∀ i, |t i| ≤ (T:ℤ))
    (volume : (m*S*U+1)^d < (U+1)^m) {E : ℝ}
    (err : ∀ i, |error t p u x α i| ≤ E) :
    ∃ (a : ℤ) (b : Fin d → ℤ), b ≠ 0 ∧
      (∀ l, |(b l:ℝ)| ≤ (m:ℝ)*U*(T:ℝ)^(m-1)*S) ∧
      |(a:ℝ)+∑ l, α l*(b l:ℝ)| ≤ (m:ℝ)*U*(T:ℝ)^(m-2)*E := by
  classical
  obtain ⟨n,hn,ncap,z⟩ := simultaneous_box (fun l i => u i l) (fun l i => cap i l) volume
  have atZero : moment n t u 0 = 0 := by
    funext l
    simpa [moment,mul_comm] using z l
  obtain ⟨j,lt,zero,nonzero⟩ := first_nonzero_moment n t u distinct hn row atZero
  have bound (i : Fin m) (a b : ℕ) (le : a ≤ b) : |(t i:ℝ)^a| ≤ (T:ℝ)^b := by
    rw [abs_pow]
    exact (pow_le_pow_left₀ (abs_nonneg _) (by exact_mod_cast nodes i) a).trans
      (pow_le_pow_right₀ (by exact_mod_cast hT) le)
  have nr (i : Fin m) : |(n i:ℝ)| ≤ (U:ℝ) := by exact_mod_cast ncap i
  obtain ⟨a,near⟩ := eliminate n t p u x α nr (fun i => bound i j (m-2) (by omega)) err
    (by positivity) (by positivity) zero
  refine ⟨a,moment n t u (j+1),nonzero,?_,near⟩
  intro l
  exact moment_cap n t u nr (fun i => bound i (j+1) (m-1) (by omega))
    (fun i l => by exact_mod_cast cap i l) (by positivity) (by positivity) l

/-- Take `U = R^d`. It is enough for `(m+1) S ≤ R^(m-d)` to obtain
strictly more source points than possible vectors of `d` scores. -/
theorem calibrated_volume {m d R S : ℕ} (dm : d < m) (r : 1 ≤ R) (s : 1 ≤ S)
    (scale : (m+1)*S ≤ R^(m-d)) : (m*S*R^d+1)^d < (R^d+1)^m := by
  have sr : 1 ≤ S*R^d := Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have side : m*S*R^d+1 ≤ R^m := by
    calc
      _ ≤ m*S*R^d+S*R^d := Nat.add_le_add_left sr _
      _ = ((m+1)*S)*R^d := by ring
      _ ≤ R^(m-d)*R^d := Nat.mul_le_mul_right _ scale
      _ = _ := by rw [←pow_add, Nat.sub_add_cancel dm.le]
  calc
    _ ≤ (R^m)^d := Nat.pow_le_pow_left side _
    _ = (R^d)^m := by rw [←pow_mul,←pow_mul,Nat.mul_comm m d]
    _ < _ := Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by omega)

/-- A lower Diophantine bound with arbitrary real exponent, stated in
terms of integer linear forms and an upper bound for their sup norm. -/
def DiophantineLower {d : ℕ} (α : Fin d → ℝ) (c κ : ℝ) : Prop :=
  ∀ (b : Fin d → ℤ), b ≠ 0 → ∀ (a : ℤ) (B : ℝ), 0 < B →
    (∀ l, |(b l:ℝ)| ≤ B) → c ≤ B^κ * |(a:ℝ)+∑ l, α l*(b l:ℝ)|

/-- The optimized power of the search parameter is `m*κ+d`. Choosing
`R` of order `S^(1/(m-d))` yields the tuple exponent `(m*κ+d)/(m-d)`. -/
theorem calibrated_bound {m d R S T : ℕ} (hm : 2 ≤ m) (dm : d < m)
    (r : 1 ≤ R) (s : 1 ≤ S) (v : 1 ≤ T) (scale : (m+1)*S ≤ R^(m-d))
    (t p : Fin m → ℤ) (u : Fin m → Fin d → ℤ) (x α : Fin d → ℝ)
    (distinct : Function.Injective t) (row : ∀ i, u i ≠ 0)
    (cap : ∀ i l, |u i l| ≤ (S:ℤ)) (nodes : ∀ i, |t i| ≤ (T:ℤ))
    {E c κ : ℝ} (dio : DiophantineLower α c κ) (err : ∀ i, |error t p u x α i| ≤ E) :
    c ≤ ((m:ℝ)*(T:ℝ)^(m-1))^(κ+1) * (R:ℝ)^((m:ℝ)*κ+d) * E := by
  obtain ⟨a,b,bne,bc,form⟩ := finite_tuple hm v t p u x α distinct row cap nodes
    (calibrated_volume dm r s scale) err
  push_cast at bc form
  let C : ℝ := (m:ℝ)*(T:ℝ)^(m-1)
  have hC : 0 < C := by dsimp [C]; positivity
  have hR : 0 < (R:ℝ) := by positivity
  have height : R^d*S ≤ R^m := by
    rw [← Nat.sub_add_cancel dm.le, pow_add R (m-d) d, Nat.mul_comm (R^d) S]
    apply Nat.mul_le_mul_right
    exact (Nat.le_mul_of_pos_left S (by omega : 0 < m+1)).trans scale
  have realHeight : (R:ℝ)^d*S ≤ (R:ℝ)^m := by exact_mod_cast height
  have capB (l : Fin d) : |(b l:ℝ)| ≤ C*(R:ℝ)^m := by
    apply (bc l).trans
    calc
      _ = C*((R:ℝ)^d*S) := by dsimp [C]; ring
      _ ≤ C*(R:ℝ)^m := mul_le_mul_of_nonneg_left realHeight hC.le
  have lower := dio b bne a (C*(R:ℝ)^m) (by positivity) capB
  have e0 := (abs_nonneg _).trans (err ⟨0,by omega⟩)
  have tbound : (T:ℝ)^(m-2) ≤ (T:ℝ)^(m-1) := pow_le_pow_right₀ (by exact_mod_cast v) (by omega)
  have near : |(a:ℝ)+∑ l, α l*(b l:ℝ)| ≤ C*(R:ℝ)^d*E := by
    apply form.trans
    dsimp [C]
    calc
      _ ≤ (m:ℝ)*(R:ℝ)^d*(T:ℝ)^(m-1)*E := by gcongr
      _ = _ := by ring
  calc
    c ≤ (C*(R:ℝ)^m)^κ * |(a:ℝ)+∑ l, α l*(b l:ℝ)| := lower
    _ ≤ (C*(R:ℝ)^m)^κ * (C*(R:ℝ)^d*E) :=
      mul_le_mul_of_nonneg_left near (Real.rpow_nonneg (by positivity) _)
    _ = _ := by
      change _ = C^(κ+1)*(R:ℝ)^((m:ℝ)*κ+d)*E
      rw [Real.mul_rpow hC.le (by positivity), Real.rpow_add_one hC.ne',
        Real.rpow_add hR, Real.rpow_mul hR.le, Real.rpow_natCast, Real.rpow_natCast]
      ring

/-- ASW quantifiers: every common moving point admits a shift that
rejects all the allowed nonzero denominator vectors and integer lifts. -/
theorem one_shift_rejects {m d R S T : ℕ} (hm : 2 ≤ m) (dm : d < m)
    (r : 1 ≤ R) (s : 1 ≤ S) (v : 1 ≤ T) (scale : (m+1)*S ≤ R^(m-d))
    (t : Fin m → ℤ) (x α : Fin d → ℝ) (distinct : Function.Injective t)
    (nodes : ∀ i, |t i| ≤ (T:ℤ)) {E c κ : ℝ} (dio : DiophantineLower α c κ)
    (thin : ((m:ℝ)*(T:ℝ)^(m-1))^(κ+1) * (R:ℝ)^((m:ℝ)*κ+d) * E < c) :
    ∃ i : Fin m, ∀ u : Fin d → ℤ, u ≠ 0 → (∀ l, |u l| ≤ (S:ℤ)) → ∀ a : ℤ,
      E < |(a:ℝ) - ∑ l, (u l:ℝ)*(x l-(t i:ℝ)*α l)| := by
  classical
  by_contra! bad
  choose u un uc p hp using bad
  exact (not_lt_of_ge (calibrated_bound hm dm r s v scale t p u x α distinct un uc nodes dio hp)) thin

/-- Rounding a positive real `D`th root incurs at most the factor
`2^β` at any nonnegative real power β. -/
theorem rounded_parameter {A D : ℕ} (a : 1 ≤ A) (d : 0 < D)
    {β : ℝ} (beta : 0 ≤ β) : ∃ R : ℕ, 1 ≤ R ∧ A ≤ R^D ∧
      (R:ℝ)^β ≤ (2:ℝ)^β*(A:ℝ)^(β/(D:ℝ)) := by
  let y := (A:ℝ)^(1/(D:ℝ))
  have dp : (0:ℝ) < D := by exact_mod_cast d
  have ap : (0:ℝ) ≤ A := by positivity
  have y1 : 1 ≤ y := Real.one_le_rpow (by exact_mod_cast a) (by positivity)
  have yp : 0 < y := by linarith
  have back : y^D = (A:ℝ) := by
    dsimp [y]
    rw [←Real.rpow_natCast,←Real.rpow_mul ap,
      show (1/(D:ℝ))*(D:ℝ)=1 by field_simp,Real.rpow_one]
  let R := ⌈y⌉₊
  have up : y ≤ (R:ℝ) := Nat.le_ceil _
  have loose : (R:ℝ) ≤ 2*y := by
    have small := Nat.ceil_lt_add_one yp.le
    dsimp [R]
    linarith
  refine ⟨R,Nat.ceil_pos.mpr yp,?_,?_⟩
  · have h := pow_le_pow_left₀ yp.le up D
    rw [back] at h
    exact_mod_cast h
  · calc
      _ ≤ (2*y)^β := Real.rpow_le_rpow (by positivity) loose beta
      _ = (2:ℝ)^β*y^β := Real.mul_rpow (by norm_num) yp.le
      _ = _ := by
        dsimp [y]
        rw [←Real.rpow_mul ap,show 1/(D:ℝ)*β=β/(D:ℝ) by ring]

/-- The finite ASW statement after eliminating the box parameter as
well: the threshold now involves only `S` raised to the tuple exponent
`(m*κ+d)/(m-d)` and explicit constants. -/
theorem uniform_tuple_type {m d S T : ℕ} (hm : 2 ≤ m) (dm : d < m)
    (s : 1 ≤ S) (v : 1 ≤ T) (t : Fin m → ℤ) (x α : Fin d → ℝ)
    (distinct : Function.Injective t) (nodes : ∀ i, |t i| ≤ (T:ℤ))
    {E c κ : ℝ} (e0 : 0 ≤ E) (k0 : 0 ≤ κ) (dio : DiophantineLower α c κ)
    (thin : ((m:ℝ)*(T:ℝ)^(m-1))^(κ+1) *
      ((2:ℝ)^((m:ℝ)*κ+d)*(((m:ℝ)+1)*S)^(((m:ℝ)*κ+d)/((m:ℝ)-d))) * E < c) :
    ∃ i : Fin m, ∀ u : Fin d → ℤ, u ≠ 0 → (∀ l, |u l| ≤ (S:ℤ)) → ∀ a : ℤ,
      E < |(a:ℝ) - ∑ l, (u l:ℝ)*(x l-(t i:ℝ)*α l)| := by
  obtain ⟨R,r,scale,power⟩ := rounded_parameter (A:=(m+1)*S) (D:=m-d)
    (Nat.mul_pos (by omega) s) (by omega) (β:=(m:ℝ)*κ+d) (by positivity)
  push_cast [Nat.cast_sub dm.le] at power
  apply one_shift_rejects hm dm r s v scale t x α distinct nodes dio
  exact (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left power (Real.rpow_nonneg (by positivity) _)) e0).trans_lt thin

end DecimalBlocks.UniformDiophantineTuple
