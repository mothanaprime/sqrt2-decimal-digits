import DecimalBlocks.PrimeStrideIsolated
import DecimalBlocks.PrimeStrideArithmetic

namespace DecimalBlocks.UnitWindowLifts

/-- Two reduced candidates at ancestries separated by the integer multiplier v.
If their Farey intervals overlap at this resolution, they are the very same
integer numerator and physical denominator. -/
theorem unique_lift {p p' y z v : ℕ} {x rad : ℝ}
    (hy : 0 < y) (hvz : 0 < v*z)
    (prim : y.Coprime p) (prim' : (v*z).Coprime p')
    (near : |(y:ℝ)*x-p| < rad) (near' : |((v*z:ℕ):ℝ)*x-p'| < rad)
    (thin : rad * ((v*z:ℕ)+ (y:ℝ)) ≤ 1) :
    y=v*z ∧ p=p' := by
  have yPos : 0 < (y:ℝ) := by exact_mod_cast hy
  have vzPos : 0 < ((v*z:ℕ):ℝ) := by exact_mod_cast hvz
  have h₁ := mul_lt_mul_of_pos_left near vzPos
  have h₂ := mul_lt_mul_of_pos_left near' yPos
  have hd : |((v*z:ℕ):ℝ)*p-y*p'| < 1 := by
    calc
      _ = |(y:ℝ)*(((v*z:ℕ):ℝ)*x-p') - ((v*z:ℕ):ℝ)*((y:ℝ)*x-p)| := by congr 1; ring
      _ ≤ |(y:ℝ)*(((v*z:ℕ):ℝ)*x-p')| + |((v*z:ℕ):ℝ)*((y:ℝ)*x-p)| := abs_sub _ _
      _ < 1 := by simp only [abs_mul,abs_of_pos vzPos,abs_of_pos yPos]; nlinarith
  have hdZ : |((v*z:ℕ):ℤ)*p-y*p'| < 1 := by exact_mod_cast hd
  have zero := Int.abs_lt_one_iff.mp hdZ
  have eq : v*z*p = y*p' := by exact_mod_cast sub_eq_zero.mp zero
  have ydiv : y ∣ v*z := prim.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right y p')
  have zdiv : v*z ∣ y := prim'.dvd_of_dvd_mul_right (eq ▸ dvd_mul_right (v*z) p)
  have denom := Nat.dvd_antisymm ydiv zdiv
  rw [←denom] at eq
  exact ⟨denom,Nat.eq_of_mul_eq_mul_left hy eq⟩

/-- A marked physical denominator contributes at each of its integral
ancestral factorizations. Any predicate on the physical row is retained. -/
theorem retain_mark {P : ℕ → ℕ → Prop} {f y z v p q : ℕ}
    (den : y=v*z) (num : p=q) : P p (f*y) ↔ P q ((v*f)*z) := by
  simp [den,num,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- At the terminal moment v=T the only possible factorization through a
positive denominator at most T has ancestor multiplier T and successor 1. -/
theorem terminal_factor {y z T : ℕ} (hT : 0<T) (hz : 0<z)
    (cap : y≤T) (relation : y=T*z) : y=T ∧ z=1 := by
  rw [relation] at cap
  have zle : z≤1 := Nat.le_of_mul_le_mul_left (by simpa using cap : T*z ≤ T*1) hT
  have zz : z=1 := by omega
  simp [relation,zz]

/-- A physical row may be marked by its prime norm, a finite sieve, the
lower radius from isolation, or a conjunction of these properties. -/
def Live (x r : ℝ) (mark : ℕ → ℕ → Prop) (f y : ℕ) : Prop :=
  ∃ p : ℕ, (f*y).Coprime p ∧ |((f*y:ℕ):ℝ)*x-p|<r ∧ mark p (f*y)

def Occupied (x r : ℝ) (mark : ℕ → ℕ → Prop) (f T : ℕ) : Prop :=
  ∃ y : ℕ, 0<y ∧ y≤T ∧ Live x r mark f y

theorem live_rescale (x r : ℝ) (mark : ℕ → ℕ → Prop) (f v z : ℕ) :
    Live x r mark f (v*z) ↔ Live x r mark (v*f) z := by
  simp [Live,Nat.mul_assoc,Nat.mul_left_comm,Nat.mul_comm]

/-- Exact two-point identity at a short lag. Every allowed physical row,
including one selected by primality, is retained with the same numerator. -/
theorem pair_iff {x r : ℝ} (mark : ℕ → ℕ → Prop) {f v T : ℕ}
    (hv : 0<v) (hr : 0 ≤ r) (thin : r*((v:ℝ)*T+T) ≤ 1) :
    Occupied x r mark f T ∧ Occupied x r mark (v*f) T ↔
      ∃ z : ℕ, 0<z ∧ z≤T ∧ v*z≤T ∧ Live x r mark (v*f) z := by
  constructor
  · rintro ⟨⟨y,hy,hTy,p,hp,e,_⟩,⟨z,hz,hTz,p',hp',e',hm'⟩⟩
    refine ⟨z,hz,hTz,?_,p',hp',e',hm'⟩
    have cop : (v*z).Coprime p' := by
      have eq : v*f*z = f*(v*z) := by ring
      rw [eq] at hp'
      exact hp'.coprime_mul_left
    have yR : (y:ℝ) ≤ T := by exact_mod_cast hTy
    have zR : (z:ℝ) ≤ T := by exact_mod_cast hTz
    have vR : (0:ℝ) ≤ v := by positivity
    have cut : r*(((v*z:ℕ):ℝ)+y) ≤ 1 := by
      push_cast
      exact (mul_le_mul_of_nonneg_left
        (add_le_add (mul_le_mul_of_nonneg_left zR vR) yR) hr).trans thin
    obtain ⟨den,_⟩ := unique_lift (x:=(f:ℝ)*x) hy (Nat.mul_pos hv hz)
      hp.coprime_mul_left cop (by simpa [Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using e)
      (by simpa [Nat.cast_mul,mul_assoc,mul_comm,mul_left_comm] using e') cut
    exact den ▸ hTy
  · rintro ⟨z,hz,hTz,hTvz,live⟩
    exact ⟨⟨v*z,Nat.mul_pos hv hz,hTvz,(live_rescale _ _ _ _ _ _).mpr live⟩,
      ⟨z,hz,hTz,live⟩⟩

/-- The terminal autocorrelation is exactly the original y=1 event. -/
theorem terminal_pair {x r : ℝ} (mark : ℕ → ℕ → Prop) {f T : ℕ}
    (hT : 0<T) (hr : 0 ≤ r) (thin : r*((T:ℝ)*T+T) ≤ 1) :
    Occupied x r mark f T ∧ Occupied x r mark (T*f) T ↔ Live x r mark (T*f) 1 := by
  rw [pair_iff mark hT hr thin]
  constructor
  · rintro ⟨z,hz,_,cap,live⟩
    have zz := (terminal_factor hT hz cap rfl).2
    simpa [zz] using live
  · intro live
    exact ⟨1,by decide,hT,by simp,live⟩

/-- The same root modulo a signed norm gives a norm-one comparison unit.
Both denominator coordinates may have either sign, so applying this to
the conjugate of the first point also covers opposite roots.  Every
common conductor coprime to the first numerator divides the unit's
second coordinate. -/
theorem oriented_unit {p q P Q F s C : ℤ} (hF : F ≠ 0)
    (n₁ : p^2-2*q^2=F) (n₂ : P^2-2*Q^2=F)
    (h₁ : F ∣ p-s*q) (h₂ : F ∣ P-s*Q) (root : F ∣ s^2-2)
    (c₁ : C ∣ q) (c₂ : C ∣ Q) (cop : IsCoprime C p) :
    ∃ u v : ℤ, u^2-2*v^2=1 ∧ P=u*p+2*v*q ∧ Q=v*p+u*q ∧ C ∣ v := by
  obtain ⟨u,v,n,a,b⟩ :=
    PrimeStrideArithmetic.unit_of_common_root hF n₁ n₂ h₁ h₂ root
  have dvp : C ∣ v*p := by
    rw [b] at c₂
    exact (dvd_add_left (dvd_mul_of_dvd_right c₁ u)).mp c₂
  exact ⟨u,v,n,a,b,cop.dvd_of_dvd_mul_right dvp⟩

/-- A scalar comparison unit recovers the original coordinates.
A negative first denominator (the conjugate orientation) is impossible
when both physical denominators are positive. -/
theorem recover_oriented_point {p q P Q u : ℤ} (pos : 0 < p) (pos' : 0 < P)
    (unit : u^2=1) (realPart : P=u*p) (imagPart : Q=u*q) :
    P=p ∧ Q=q := by
  have hu : u=1 ∨ u= -1 := by
    have h : (u-1)*(u+1)=0 := by nlinarith [unit]
    rcases mul_eq_zero.mp h with left | right
    · left; omega
    · right; omega
  rcases hu with rfl | rfl
  · simp_all
  · simp_all
    omega

/-- For the equal orientation, the archimedean determinant bound forces
equality as soon as it is smaller than the common conductor times the
absolute norm.  The decimal rows can take C=9 even at time zero. -/
theorem same_root_unique {p q P Q F s C : ℤ} (hF : F ≠ 0)
    (hp : 0 < p) (hP : 0 < P) (hC : 0 < C)
    (n₁ : p^2-2*q^2=F) (n₂ : P^2-2*Q^2=F)
    (h₁ : F ∣ p-s*q) (h₂ : F ∣ P-s*Q) (root : F ∣ s^2-2)
    (c₁ : C ∣ q) (c₂ : C ∣ Q) (cop : IsCoprime C p)
    (thin : |p*Q-P*q| < C*|F|) : P=p ∧ Q=q := by
  obtain ⟨u,v,n,a,b,dvd⟩ := oriented_unit hF n₁ n₂ h₁ h₂ root c₁ c₂ cop
  have det : p*Q-P*q=F*v := by
    rw [a,b,←n₁]
    ring
  rw [det,abs_mul,mul_comm C] at thin
  have small : |v| < C := (mul_lt_mul_iff_of_pos_left (abs_pos.mpr hF)).mp thin
  have zero : v=0 := by
    by_contra hv
    have big := Int.natAbs_le_of_dvd_ne_zero dvd hv
    have : |C| ≤ |v| := by
      simpa only [Int.natCast_natAbs] using (Int.ofNat_le.mpr big)
    rw [abs_of_pos hC] at this
    omega
  subst v
  simp only [zero_pow (by decide : 2 ≠ 0), mul_zero, sub_zero,
    zero_mul, add_zero, zero_add] at n a b
  exact recover_oriented_point hp hP n a b

/-- A stopping node branches into its disjoint first-hit cylinders.
If their total mass is at most u times the parent's mass at every
restart, m successive selections cost a factor of at most u^m. -/
theorem stopping_cylinder_tail {ι : Type*} (children : ι → Finset ι)
    (mass : ι → ℝ) (tail : ℕ → ι → ℝ) {u : ℝ} (hu : 0 ≤ u)
    (initial : ∀ j, tail 0 j ≤ mass j)
    (partition : ∀ m j, tail (m+1) j ≤ ∑ t ∈ children j, tail m t)
    (firstHit : ∀ j, ∑ t ∈ children j, mass t ≤ u*mass j) :
    ∀ m j, tail m j ≤ u^m*mass j := by
  intro m
  induction m with
  | zero => simpa using initial
  | succ m ih =>
    intro j
    calc
      tail (m+1) j ≤ ∑ t ∈ children j, tail m t := partition m j
      _ ≤ ∑ t ∈ children j, u^m*mass t := Finset.sum_le_sum (fun t _ => ih t)
      _ = u^m * ∑ t ∈ children j, mass t := (Finset.mul_sum ..).symm
      _ ≤ u^m * (u*mass j) := mul_le_mul_of_nonneg_left (firstHit j) (pow_nonneg hu m)
      _ = u^(m+1)*mass j := by rw [pow_succ,mul_assoc]

end DecimalBlocks.UnitWindowLifts
