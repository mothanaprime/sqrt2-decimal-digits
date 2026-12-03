import DecimalBlocks.SinglePellCoefficient

namespace DecimalBlocks.FixedHCoeffOrbit

open Finset

/-- Eliminate the common late power and scale to the fixed right endpoint.
`w` is the decimal factor from the later of the two rows to the endpoint. -/
theorem aligned_error (x U a b p q w E : ℝ) (g : ℕ) (hw : 0 ≤ w) (hE : 0 ≤ E)
    (h₁ : |p-(U+a)*x| ≤ E) (h₂ : |q-((10:ℝ)^g*U+b)*x| ≤ E) :
    |w*(10^g*p-q)-x*(w*10^g*a-w*b)| ≤ w*(2*E)*10^g := by
  have form : w*(10^g*p-q)-x*(w*10^g*a-w*b) =
      w*((10:ℝ)^g*(p-(U+a)*x) - (q-(10^g*U+b)*x)) := by ring
  rw [form, abs_mul, abs_of_nonneg hw]
  have first : |(10:ℝ)^g*(p-(U+a)*x)| ≤ (10:ℝ)^g * E := by
    rw [abs_mul, abs_of_nonneg (by positivity : (0:ℝ) ≤ 10^g)]
    exact mul_le_mul_of_nonneg_left h₁ (by positivity)
  have bound := (abs_sub ((10:ℝ)^g*(p-(U+a)*x)) (q-(10^g*U+b)*x)).trans
    (add_le_add first h₂)
  have one : (1:ℝ) ≤ 10^g := one_le_pow₀ (by norm_num)
  calc
    _ ≤ w*(10^g*E+E) := mul_le_mul_of_nonneg_left bound hw
    _ ≤ _ := by nlinarith [mul_nonneg hw (mul_nonneg hE (sub_nonneg.mpr one))]

/-- Product after the decimal factor of each aligned difference is paid for
at the primes 2 and 5. Only the sum of the gaps appears. -/
theorem packet_product {r : ℕ} (a g : Fin r → ℕ) (L : Fin r → ℝ) (E : ℝ)
    (h : ∀ i, |L i| ≤ (10:ℝ)^(a i) * (2*E)*10^(g i)) :
    (∏ i, |L i| / (10:ℝ)^(a i)) ≤ (2*E)^r * 10^(∑ i, g i) := by
  calc
    _ ≤ ∏ i, ((2*E)*(10:ℝ)^(g i)) := by
      apply prod_le_prod (fun i _ => by positivity)
      intro i _
      rw [div_le_iff₀ (by positivity : (0:ℝ)<10^(a i))]
      exact (h i).trans (by ring_nf; rfl)
    _ = _ := by rw [prod_mul_distrib, Finset.prod_pow_eq_pow_sum]; simp

/-- A single common Pell denominator gives distinct positive offsets,
with the same error and without trailing zeros. -/
theorem shared_denominator (q I : ℕ) (hI : 0 < I) (hq : 10^I < q) (hnd : ¬ 10 ∣ q) :
    0 < q-10^I ∧ ¬10 ∣ (q-10^I) ∧ 10^I+(q-10^I)=q := by
  have hd : 10 ∣ 10^I := dvd_pow_self _ hI.ne'
  have sum : 10^I+(q-10^I)=q := by omega
  refine ⟨by omega, ?_, sum⟩
  intro he
  exact hnd (sum ▸ dvd_add hd he)

/-- The traces 2p of every Pell unit have no factor 5. -/
theorem trace_prime_five (p q : ℤ) (h : p^2-2*q^2=1 ∨ p^2-2*q^2 = -1) : ¬5 ∣ 2*p := by
  intro hd
  have p0 : p%5=0 := by omega
  have qsq : q^2%5 = 0 ∨ q^2%5 = 1 ∨ q^2%5 = 4 := by
    rw [pow_two, Int.mul_emod]
    have hq : 0 ≤ q%5 := Int.emod_nonneg _ (by decide)
    have hq' : q%5<5 := Int.emod_lt_of_pos _ (by decide)
    interval_cases q%5 <;> norm_num
  rcases h with h|h <;> replace h := congrArg (fun a : ℤ => a%5) h <;>
    simp only at h <;> rw [Int.sub_emod, Int.mul_emod, show p^2%5=0 by simp [pow_two,Int.mul_emod,p0]] at h <;>
    rcases qsq with r|r|r <;> rw [r] at h <;> norm_num at h

/-- A badly approximable number whose shifted tails have one leading pulse
and a separated remainder has a uniform cubic inhomogeneous lower bound. -/
theorem cubic_obstruction {c D m l e M : ℝ} (hc : 0<c) (hc' : c≤1) (hD : 0<D)
    (hm : 0<m) (hl : 1≤l) (hM : 1≤M) (he : 0≤e) (direct : c≤(D+l)*e)
    (first : c*m ≤ l*m*e+2*M*l) (second : c*D ≤ D*m^2*l*e+2*M*l) :
    c^3 ≤ 32*M^2*l^3*e := by
  have lpos : 0<l := by linarith
  have lpow : l ≤ l^3 := by nlinarith [mul_nonneg (sub_nonneg.mpr hl) (show 0≤l*(l+1) by positivity)]
  have mpos : 0<M := by linarith
  have mge : 1 ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0≤M+1 by linarith)]
  have factor : M*l ≤ M^2*l^3 := by
    have MM : M ≤ M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) mpos.le]
    gcongr
  by_cases h : c*D ≤ 4*M*l
  · have h1 : c^2 ≤ 5*M*l*e := by
      nlinarith [mul_le_mul_of_nonneg_left direct hc.le,
        mul_le_mul_of_nonneg_right h he,
        mul_le_mul_of_nonneg_right hc' (show 0≤l*e by positivity),
        mul_le_mul_of_nonneg_right hM (show 0≤l*e by positivity)]
    nlinarith [mul_le_mul_of_nonneg_right hc' (sq_nonneg c), mul_le_mul_of_nonneg_right factor he]
  by_cases g : c ≤ 2*l*e
  · have c2 : c^2 ≤ 1 := by nlinarith [mul_nonneg (sub_nonneg.mpr hc') (show 0≤1+c by linarith)]
    nlinarith [mul_le_mul_of_nonneg_right c2 hc.le, mul_le_mul_of_nonneg_right factor he,
      mul_le_mul_of_nonneg_right hM (show 0≤l*e by positivity)]
  have msmall : m*c ≤ 4*M*l := by nlinarith [mul_le_mul_of_nonneg_right (le_of_not_ge g) hm.le]
  have m2 := mul_self_le_mul_self (show 0≤m*c by positivity) msmall
  have cterm : c ≤ 2*m^2*l*e := by
    by_contra! bad
    nlinarith [mul_lt_mul_of_pos_left bad hD]
  nlinarith [mul_le_mul_of_nonneg_right m2 (show 0≤2*l*e by positivity),
    mul_le_mul_of_nonneg_right cterm (sq_nonneg c)]

/-- Both directions of the rational lifting P/Q ↦ (P*Q+M)/Q².
The reverse identity avoids dividing by the variable coefficient M. -/
theorem fold_residues (P Q M a v : ℤ) (b : ℤ) (hb : b=a*(P*Q+M)-v*Q^2) :
    Q*(a*P-v*Q) = b-M*a ∧
      Q*(b*P-(a*P^2+v*M-v*P*Q)*Q) = M*b-M^2*a := by
  subst b
  constructor <;> ring

/-- e is a lower bound on the finite Markov product at the smaller
rational. `forward` and `backward` are its applications to the two
integer identities in `fold_residues`. -/
theorem fold_markov_loss {e Q M a b : ℝ} (he : e≤1) (hQ : 0<Q) (hM : 1≤M)
    (ha : 0<a) (hb : 0<b)
    (forward : a<Q → e*Q^2 ≤ a*(b+M*a))
    (backward : b<Q → e*Q^2 ≤ b*(M*b+M^2*a)) :
    e*Q^2 ≤ (M^2+M)*a*b := by
  have mpos : 0<M := by linarith
  have m2 : 1≤M^2 := by nlinarith [mul_nonneg (sub_nonneg.mpr hM) (show 0≤M+1 by linarith)]
  by_cases hab : a≤b
  · by_cases h : a<Q
    · exact (forward h).trans (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hab) (show 0≤M*a by positivity),
         mul_nonneg (sub_nonneg.mpr m2) (show 0≤a*b by positivity)])
    · have qq : Q*Q≤a*b := mul_le_mul (le_of_not_gt h) ((le_of_not_gt h).trans hab) hQ.le ha.le
      nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg Q),
        mul_nonneg (sub_nonneg.mpr m2) (show 0≤a*b by positivity),
        show 0≤M*a*b by positivity]
  · have hba := le_of_not_ge hab
    by_cases h : b<Q
    · exact (backward h).trans (by
        nlinarith [mul_nonneg (sub_nonneg.mpr hba) (show 0≤M*b by positivity)])
    · have qq : Q*Q≤a*b := mul_le_mul ((le_of_not_gt h).trans hba) (le_of_not_gt h) hQ.le ha.le
      nlinarith [mul_le_mul_of_nonneg_right he (sq_nonneg Q),
        mul_nonneg (sub_nonneg.mpr m2) (show 0≤a*b by positivity),
        show 0≤M*a*b by positivity]

/-- Finite Markov lower bound, for every rational-lattice residue rather
than only the smallest representative. Signs of trial denominators are free. -/
def RationalGap (P Q : ℤ) (e : ℝ) : Prop :=
  ∀ a v : ℤ, 0 < |a| → |a| < Q → e * Q ≤ |(a:ℝ)| * |((a*P-v*Q:ℤ):ℝ)|

theorem lift_rational_gap {P Q M : ℤ} {e : ℝ} (he : e≤1) (hQ : 0<Q) (hM : 1≤M)
    (old : RationalGap P Q e) (nonzero : ∀ a v : ℤ, 0 < |a| → |a| < Q^2 → a*(P*Q+M)≠ v*Q^2) :
    RationalGap (P*Q+M) (Q^2) (e/(M^2+M)) := by
  intro a v hap has
  let b := a*(P*Q+M)-v*Q^2
  have bn : b≠0 := sub_ne_zero.mpr (nonzero a v hap has)
  have qpos : (0:ℝ)<Q := by exact_mod_cast hQ
  have mpos : (1:ℝ)≤M := by exact_mod_cast hM
  have mz : (0:ℝ)≤M := by linarith
  have aa : 0< |(a:ℝ)| := abs_pos.mpr (by exact_mod_cast (abs_pos.mp hap))
  have bb : 0< |(b:ℝ)| := abs_pos.mpr (by exact_mod_cast bn)
  obtain ⟨ef,eb⟩ := fold_residues P Q M a v b rfl
  have low (u w : ℤ) (hu : 0< |u|) (hu' : |(u:ℝ)|<Q) :
      e * (Q:ℝ)^2 ≤ |(u:ℝ)| * |((Q*(u*P-w*Q):ℤ):ℝ)| := by
    have t := old u w hu (by exact_mod_cast hu')
    have qr := mul_le_mul_of_nonneg_right t qpos.le
    rw [Int.cast_mul, abs_mul, abs_of_nonneg qpos.le]
    nlinarith only [qr]
  have hf (ha : |(a:ℝ)| < Q) : e*(Q:ℝ)^2 ≤ |(a:ℝ)| * (|(b:ℝ)| + M* |(a:ℝ)|) := by
    have l := low a v hap ha
    rw [ef, Int.cast_sub, Int.cast_mul] at l
    have t := abs_sub (b:ℝ) ((M:ℝ)*a)
    rw [abs_mul, abs_of_nonneg mz] at t
    exact l.trans (mul_le_mul_of_nonneg_left t aa.le)
  have hb (h : |(b:ℝ)| < Q) : e*(Q:ℝ)^2 ≤ |(b:ℝ)| * ((M:ℝ)* |(b:ℝ)| + M^2* |(a:ℝ)|) := by
    have l := low b (a*P^2+v*M-v*P*Q) (abs_pos.mpr bn) h
    have cf (i j k : ℤ) : ((i*j-i^2*k:ℤ):ℝ) = (i:ℝ)*j-(i:ℝ)^2*k := by push_cast; ring
    rw [eb, cf] at l
    have t := abs_sub ((M:ℝ)*b) ((M:ℝ)^2*a)
    rw [abs_mul, abs_mul, abs_of_nonneg mz, abs_of_nonneg (sq_nonneg (M:ℝ))] at t
    exact l.trans (mul_le_mul_of_nonneg_left t bb.le)
  have step := fold_markov_loss he qpos mpos aa bb hf hb
  change e/((M:ℝ)^2+M) * ((Q^2:ℤ):ℝ) ≤ |(a:ℝ)| * |(b:ℝ)|
  rw [Int.cast_pow, div_mul_eq_mul_div, div_le_iff₀ (by positivity : (0:ℝ)<M^2+M)]
  nlinarith only [step]

end DecimalBlocks.FixedHCoeffOrbit

