import DecimalBlocks.QuadraticWindows
import DecimalBlocks.PrimeStrideMomentBox

namespace DecimalBlocks.PrimeStrideMoments

open scoped BigOperators

/-- A quadratic norm gives a scale-independent bound at either sign. -/
theorem sqrt_two_gap (p b : ℤ) (hn : b ≠ 0) :
    1 ≤ 4 * |(b:ℝ)| * |(p:ℝ) + Real.sqrt 2 * b| := by
  have bs : (1:ℝ) ≤ |(b:ℝ)| := by exact_mod_cast Int.one_le_abs hn
  have rt : Real.sqrt 2 ≤ 3/2 := (Real.sqrt_le_iff).mpr ⟨by norm_num,by norm_num⟩
  have rs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have irr := irrational_sqrt_two.intCast_mul hn
  have nz : p^2-2*b^2 ≠ 0 := by
    intro h
    have h' : (p:ℝ)^2-2*(b:ℝ)^2=0 := by exact_mod_cast h
    have eq : ((b:ℝ)*Real.sqrt 2)^2=(p:ℝ)^2 := by rw [mul_pow,rs]; linarith
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp eq with hp | hm
    · exact irr.ne_int p hp
    · exact irr.ne_int (-p) (by simpa using hm)
  have norm : (1:ℝ) ≤ |(p:ℝ)^2-2*(b:ℝ)^2| := by exact_mod_cast Int.one_le_abs nz
  have hnrm : ((p:ℝ)-Real.sqrt 2*b)*((p:ℝ)+Real.sqrt 2*b)=p^2-2*(b:ℝ)^2 := by
    linear_combination -(b:ℝ)^2*rs
  rw [←hnrm,abs_mul] at norm
  by_cases sm : |(p:ℝ)+Real.sqrt 2*b| ≤ 1
  · have h := abs_sub ((p:ℝ)+Real.sqrt 2*b) (2*(Real.sqrt 2)*b)
    have eq : ((p:ℝ)+Real.sqrt 2*b)-(2*Real.sqrt 2*b) = p-Real.sqrt 2*b := by ring
    rw [eq,abs_mul (2*Real.sqrt 2),abs_of_nonneg (by positivity : 0≤2*Real.sqrt 2)] at h
    have ub : |(p:ℝ)-Real.sqrt 2*b| ≤ 4*|(b:ℝ)| := by
      nlinarith [mul_le_mul_of_nonneg_right rt (abs_nonneg (b:ℝ))]
    exact norm.trans (mul_le_mul_of_nonneg_right ub (abs_nonneg _))
  · exact one_le_mul_of_one_le_of_one_le (by linarith) (le_of_not_ge sm)

def moment {m : ℕ} (n s t : Fin m → ℤ) (j : ℕ) : ℤ :=
  ∑ i, n i*s i*t i^j

/-- A nonzero moment immediately followed by a zero one consumes error
budget, independently of the moving phase x. -/
theorem last_moment_bound {m j : ℕ} (n s t p : Fin m → ℤ)
    {x E S U V : ℝ} (err : ∀ i, |(p i:ℝ)-s i*((t i:ℝ)*x-Real.sqrt 2)| ≤ E)
    (hc : ∀ i, |(n i:ℝ)| ≤ U) (hs : ∀ i, |(s i:ℝ)| ≤ S)
    (ht : ∀ i, |(t i:ℝ)^j| ≤ V) (u0 : 0 ≤ U) (s0 : 0 ≤ S) (v0 : 0 ≤ V)
    (hn : moment n s t j ≠ 0) (hz : moment n s t (j+1) = 0) :
    1 ≤ 4*((m:ℝ)*U*S*V)*((m:ℝ)*U*V*E) := by
  have size : |(moment n s t j:ℝ)| ≤ (m:ℝ)*U*S*V := by
    unfold moment
    push_cast
    calc _ ≤ ∑ i, |(n i:ℝ)*s i*t i^j| := Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ : Fin m, U*S*V := by
           apply Finset.sum_le_sum
           intro i _
           rw [abs_mul,abs_mul]
           exact mul_le_mul (mul_le_mul (hc i) (hs i) (abs_nonneg _) u0) (ht i)
             (abs_nonneg _) (mul_nonneg u0 s0)
         _ = _ := by simp; ring
  let z : ℤ := ∑ i, n i*t i^j*p i
  have nxt : ((∑ i, (n i:ℝ)*(s i:ℝ)*(t i:ℝ)^(j+1)) * x) = 0 := by
    have h := congrArg (fun k : ℤ => (k:ℝ)) hz
    unfold moment at h
    push_cast at h
    simp [h]
  have eq : (z:ℝ) + Real.sqrt 2 * (moment n s t j:ℝ) =
      ∑ i, ((n i:ℝ)*(t i:ℝ)^j) * ((p i:ℝ)-s i*((t i:ℝ)*x-Real.sqrt 2)) := by
    dsimp [z,moment]
    push_cast
    rw [← sub_zero ((∑ i, (n i:ℝ)*(t i:ℝ)^j*(p i:ℝ))+
      Real.sqrt 2*(∑ i, (n i:ℝ)*(s i:ℝ)*(t i:ℝ)^j)), ← nxt,
      Finset.mul_sum,Finset.sum_mul, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [pow_succ]
    ring
  have form : |(z:ℝ)+Real.sqrt 2*(moment n s t j:ℝ)| ≤ (m:ℝ)*U*V*E := by
    rw [eq]
    calc _ ≤ ∑ i, |((n i:ℝ)*(t i:ℝ)^j) * ((p i:ℝ)-s i*((t i:ℝ)*x-Real.sqrt 2))| :=
              Finset.abs_sum_le_sum_abs _ _
         _ ≤ ∑ _ : Fin m, U*V*E := by
           apply Finset.sum_le_sum
           intro i _
           rw [abs_mul,abs_mul]
           exact mul_le_mul (mul_le_mul (hc i) (ht i) (abs_nonneg _) u0) (err i)
             (abs_nonneg _) (mul_nonneg u0 v0)
         _ = _ := by simp; ring
  exact (sqrt_two_gap z _ hn).trans (mul_le_mul (by linarith only [size]) form (abs_nonneg _)
    (by positivity))

/-- Finite many-shift theorem. The box inequality and the displayed lower
bound give the exponent (m-1)/(m+1) after optimizing U. -/
theorem many_shift_bound {m S T U : ℕ} (hm : 2 ≤ m) (hT : 1 ≤ T)
    (s t p : Fin m → ℤ) (distinct : Function.Injective t)
    (nonzero : ∀ i, s i ≠ 0) (hs : ∀ i, |s i| ≤ (S:ℤ)) (ht : ∀ i, |t i| ≤ (T:ℤ))
    (box : m*(S*T^(m-1))*U+1 < (U+1)^m)
    {x E : ℝ} (err : ∀ i, |(p i:ℝ)-s i*((t i:ℝ)*x-Real.sqrt 2)| ≤ E) :
    1 ≤ 4*((m:ℝ)*U*S*(T:ℝ)^(m-2))*((m:ℝ)*U*(T:ℝ)^(m-2)*E) := by
  classical
  obtain ⟨n,hn,cap,zero⟩ := PrimeStrideMomentBox.box_relation
    (fun i => s i*t i^(m-1)) (U:=U) (A:=S*T^(m-1)) (fun i => by
      rw [abs_mul,abs_pow]
      push_cast
      exact mul_le_mul (hs i) (pow_le_pow_left₀ (abs_nonneg _) (ht i) _)
        (pow_nonneg (abs_nonneg _) _) (Int.natCast_nonneg _)) box
  have top : moment n s t (m-1) = 0 := by
    unfold moment
    simpa only [mul_comm (s _ * _),mul_assoc] using zero
  have ns : (fun i => n i*s i) ≠ 0 := by
    intro eq
    apply hn
    funext i
    exact (mul_eq_zero.mp (congrFun eq i)).resolve_right (nonzero i)
  obtain ⟨i,hi⟩ := PrimeStrideMomentBox.exists_nonzero_moment t _ distinct ns
  let pred := fun j => moment n s t j ≠ 0
  let j := Nat.findGreatest pred (m-1)
  have nz : pred j := Nat.findGreatest_spec (show i.val ≤ m-1 by omega) hi
  have capj : j ≤ m-1 := Nat.findGreatest_le _
  have lt : j < m-1 := lt_of_le_of_ne capj (fun eq => nz (eq ▸ top))
  have next : moment n s t (j+1) = 0 := by
    by_contra ne
    have big : j+1 ≤ j := Nat.le_findGreatest (show j+1 ≤ m-1 by omega) ne
    omega
  apply last_moment_bound n s t p err (j:=j) (S:=(S:ℝ)) (U:=(U:ℝ)) (V:=(T:ℝ)^(m-2))
    (fun a => by exact_mod_cast cap a) (fun a => by exact_mod_cast hs a) _
    (by positivity) (by positivity) (by positivity) nz next
  intro a
  rw [abs_pow]
  have bound : |(t a:ℝ)| ≤ (T:ℝ) := by exact_mod_cast ht a
  exact (pow_le_pow_left₀ (abs_nonneg _) bound _).trans
    (pow_le_pow_right₀ (by exact_mod_cast hT) (by omega))

/-- The denominator of the triple Pell unit splits into three comparable
factors when the original unit has norm one. -/
theorem triple_pell_factor {a b : ℤ} (unit : a^2-2*b^2=1) :
    3*a^2*b+2*b^3=b*(2*a-1)*(2*a+1) := by
  linear_combination -b*unit

end DecimalBlocks.PrimeStrideMoments
