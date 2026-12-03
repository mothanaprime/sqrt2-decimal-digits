import DecimalBlocks.PrimeWindowRampSieve
import Mathlib.NumberTheory.Divisors

namespace DecimalBlocks.PrimeWindowSourceOrder

open Finset

/-- All powers of 1+u lie in a single residue class modulo gcd(λ,u).
The number of lifts of that class bounds the multiplicative order. -/
theorem order_le_lift_count (u : ℕ) {L : ℕ} (pos : 0<L) :
    orderOf ((1+u : ℕ) : ZMod L) ≤ L / L.gcd u := by
  let g := L.gcd u
  let a := 1+u
  have gp : 0<g := Nat.gcd_pos_of_pos_left _ pos
  have dv : g ∣ L := Nat.gcd_dvd_left _ _
  have base : a ≡ 1 [MOD g] := by
    simpa [a] using (Nat.modEq_zero_iff_dvd.mpr (Nat.gcd_dvd_right L u)).add_left 1
  have residue (j : ℕ) : (a^j % L)%g = 1%g := by
    rw [Nat.mod_mod_of_dvd _ dv]
    simpa only [one_pow] using base.pow j
  let code (j : ℕ) := (a^j % L)/g
  have count : (range (orderOf (a : ZMod L))).card ≤ (range (L/g)).card := by
    apply card_le_card_of_injOn code
    · intro j _
      apply mem_range.mpr
      apply (Nat.div_lt_iff_lt_mul gp).mpr
      rw [Nat.div_mul_cancel dv]
      exact Nat.mod_lt _ pos
    · intro j hj k hk eq
      have same : (a^j % L)/g = (a^k % L)/g := eq
      have h1 := Nat.mod_add_div (a^j%L) g
      have h2 := Nat.mod_add_div (a^k%L) g
      rw [residue, same] at h1
      rw [residue] at h2
      have equal : (a^j%L) = (a^k%L) := h1.symm.trans h2
      apply pow_injOn_Iio_orderOf (x := (a : ZMod L)) (mem_range.mp hj) (mem_range.mp hk)
      simpa only [Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ L).2 equal
  simpa [a,g] using count

/-- A stride coprime to the original order disappears from the gcd.
This is the order lower bound for every actual source-label denominator. -/
theorem decimal_order_quotient {L q t : ℕ} (pos : 0<L) (qt : q*t≠0)
    (cop : q.Coprime (orderOf (10 : ZMod L))) :
    orderOf (10 : ZMod L) / (orderOf (10 : ZMod L)).gcd t ≤
      L / L.gcd (10^(q*t)-1) := by
  have hp : 1 ≤ (10:ℕ)^(q*t) := Nat.one_le_pow _ _ (by decide)
  have add : 1+((10:ℕ)^(q*t)-1)=10^(q*t) := by omega
  have le := order_le_lift_count (u := (10:ℕ)^(q*t)-1) pos
  rw [add, Nat.cast_pow] at le
  norm_num1 at le
  rw [orderOf_pow' _ qt, Nat.gcd_comm _ (q*t), Nat.Coprime.gcd_mul_left_cancel t cop,
    Nat.gcd_comm t] at le
  exact le

private theorem unit_repunit {m : ℕ} (n : ℕ) :
    m ∣ (10:ℕ)^n-1 ↔ orderOf (10 : ZMod m) ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_zmod_eq_zero_iff_dvd,
    Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_one]
  exact sub_eq_zero

/-- All candidate strides coprime to the decimal order give exactly the
same source denominator for the same label in a fixed block. -/
theorem stride_independent_gcd {L q : ℕ} (cop : q.Coprime (orderOf (10 : ZMod L)))
    (t : ℕ) : L.gcd (10^(q*t)-1) = L.gcd (10^t-1) := by
  have iff (m : ℕ) (dv : m ∣ L) :
      m ∣ (10:ℕ)^(q*t)-1 ↔ m ∣ 10^t-1 := by
    have ov : orderOf (10 : ZMod m) ∣ orderOf (10 : ZMod L) := by
      apply (unit_repunit _).mp
      exact dv.trans ((unit_repunit _).mpr dvd_rfl)
    have gcd : (orderOf (10 : ZMod m)).Coprime q := (cop.of_dvd_right ov).symm
    rw [unit_repunit, unit_repunit]
    exact gcd.dvd_mul_left
  exact Nat.dvd_antisymm
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((iff _ (Nat.gcd_dvd_left ..)).mp (Nat.gcd_dvd_right ..)))
    (Nat.dvd_gcd (Nat.gcd_dvd_left ..) ((iff _ (Nat.gcd_dvd_left ..)).mpr (Nat.gcd_dvd_right ..)))

/-- The square-divisibility condition replaces the true geometric source
phase by its exact affine progression modulo the integers. -/
theorem geometric_source_phase {b U A : ℤ} (bne : b≠0) (flat : b ∣ U^2)
    (v : ℕ) (P : ℤ) :
    ∃ K : ℤ, P-(1+(U:ℝ))^v*((A:ℝ)/b) =
      (K:ℝ)-(A:ℝ)/b-(v:ℝ)*((U:ℝ)*A/b) := by
  obtain ⟨z,hz⟩ := flat.trans (PrimeWindowRampSieve.binomial_remainder U v)
  have zz : (1+(U:ℝ))^v-1-(v:ℝ)*U=(b:ℝ)*z := by exact_mod_cast hz
  have br : (b:ℝ)≠0 := by exact_mod_cast bne
  refine ⟨P-z*A, ?_⟩
  push_cast
  field_simp
  linear_combination -(A:ℝ)*zz

/-- Two affine hits within a window of diameter less than 1/D yield
the same index modulo the reduced denominator D. -/
theorem mesh_window_class {D m n : ℕ} {A p l : ℤ} {x ε : ℝ}
    (dp : 0<D) (cop : IsCoprime (D:ℤ) A)
    (left : |x+(m:ℝ)*((A:ℝ)/D)-p| ≤ ε)
    (right : |x+(n:ℝ)*((A:ℝ)/D)-l| ≤ ε) (short : 2*(D:ℝ)*ε<1) :
    m ≡ n [MOD D] := by
  have dr : 0<(D:ℝ) := by exact_mod_cast dp
  have rid : (((((n:ℤ)-(m:ℤ))*A-(D:ℤ)*(l-p):ℤ) : ℝ)) =
      D*((x+(n:ℝ)*((A:ℝ)/D)-l) - (x+(m:ℝ)*((A:ℝ)/D)-p)) := by
    push_cast
    field_simp
    ring
  have small : |(((((n:ℤ)-(m:ℤ))*A-(D:ℤ)*(l-p):ℤ) : ℝ))|<1 := by
    rw [rid, abs_mul, abs_of_pos dr]
    have near := (abs_sub (x+(n:ℝ)*((A:ℝ)/D)-l) (x+(m:ℝ)*((A:ℝ)/D)-p)).trans
      (add_le_add right left)
    nlinarith [mul_le_mul_of_nonneg_left near dr.le]
  have si : |((n:ℤ)-(m:ℤ))*A-(D:ℤ)*(l-p)|<1 := by exact_mod_cast small
  obtain ⟨lo,hi⟩ := abs_lt.mp si
  have eq : ((n:ℤ)-(m:ℤ))*A=(D:ℤ)*(l-p) := by omega
  exact Nat.modEq_iff_dvd.mpr (cop.dvd_of_dvd_mul_right ⟨l-p,eq⟩)

/-- Each source residue has at most one good quotient residue. The resulting
capacity is s+floor(w/D), uniformly in the individual choices of residues. -/
theorem block_capacity (S : Finset ℕ) {w s D : ℕ} (hs : 0<s) (hd : 0<D)
    (span : ∀ i ∈ S, i < w)
    (good : ∀ i ∈ S, ∀ j ∈ S, i%s=j%s → i/s ≡ j/s [MOD D]) :
    S.card ≤ s+w/D := by
  let code (i : ℕ) := (i%s, i/s/D)
  have cnt : S.card ≤ ((range s) ×ˢ (range (w/s/D+1))).card := by
    apply card_le_card_of_injOn code
    · intro i hi
      exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs), mem_range.mpr
        (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (span i hi).le)))⟩
    · intro i hi j hj eq
      have rem : i%s = j%s := congrArg Prod.fst eq
      have quot : i/s/D=j/s/D := congrArg Prod.snd eq
      have rem2 : i/s%D=j/s%D := good i hi j hj rem
      have h1 := Nat.mod_add_div (i/s) D
      have h2 := Nat.mod_add_div (j/s) D
      rw [quot, rem2] at h1
      have eq2 := h1.symm.trans h2
      have i1 := Nat.mod_add_div i s
      have j1 := Nat.mod_add_div j s
      rw [rem, eq2, j1] at i1
      exact i1.symm
  simp only [card_product, card_range, Nat.mul_add, Nat.mul_one] at cnt
  have cap : s*(w/s/D) ≤ w/D := by
    apply (Nat.le_div_iff_mul_le hd).mpr
    calc
      _ = ((w/s/D)*D)*s := by ring
      _ ≤ (w/s)*s := by gcongr; exact Nat.div_mul_le_self _ _
      _ ≤ w := Nat.div_mul_le_self _ _
  omega

private theorem cancelled_dvd (b u n : ℕ) (hb : 0<b) :
    b / b.gcd u ∣ n ↔ b ∣ u*n := by
  constructor
  · rintro ⟨j, rfl⟩
    obtain ⟨v, hv⟩ := Nat.gcd_dvd_right b u
    refine ⟨v*j, ?_⟩
    calc
      _ = (b.gcd u*(b/b.gcd u))*(v*j) := by
        conv_lhs => lhs; rw [hv]
        ring
      _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left b u)]
  · intro d
    have mod0 : u*n ≡ u*0 [MOD b] := by simpa using Nat.modEq_zero_iff_dvd.mpr d
    exact Nat.modEq_zero_iff_dvd.mp (mod0.cancel_left_div_gcd hb)

/-- Cancelling two factors from a denominator can be done in either order.
This relates the reduced intercept denominator and the source lift λ. -/
theorem successive_cancellation {b : ℕ} (hb : 0<b) (u v : ℕ) :
    (b / b.gcd v) / (b/b.gcd v).gcd u =
      (b / b.gcd u) / (b/b.gcd u).gcd v := by
  have pos (a : ℕ) : 0 < b/b.gcd a :=
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left b a)) (Nat.gcd_pos_of_pos_left _ hb)
  have iff (n : ℕ) :
      (b/b.gcd v)/(b/b.gcd v).gcd u ∣ n ↔ (b/b.gcd u)/(b/b.gcd u).gcd v ∣ n := by
    rw [cancelled_dvd _ _ _ (pos v), cancelled_dvd _ _ _ (pos u),
      cancelled_dvd _ _ _ hb, cancelled_dvd _ _ _ hb, mul_left_comm v u]
  exact Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl)

/-- The reduced phase numerator does not alter the canonical lift
modulus, including when the lag factor has common primes with b. -/
theorem canonical_source_modulus {b a : ℕ} (hb : 0<b) (cop : b.Coprime a) (u v : ℕ) :
    b/b.gcd (u*(a*v)) = (b/b.gcd u)/(b/b.gcd u).gcd v := by
  have pos : 0 < b/b.gcd u :=
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left b u)) (Nat.gcd_pos_of_pos_left _ hb)
  have iff (n : ℕ) : b/b.gcd (u*(a*v)) ∣ n ↔ (b/b.gcd u)/(b/b.gcd u).gcd v ∣ n := by
    rw [cancelled_dvd _ _ _ hb, cancelled_dvd _ _ _ pos, cancelled_dvd _ _ _ hb,
      show u*(a*v)*n = a*(u*(v*n)) by ring, cop.dvd_mul_left]
  exact Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl)

/-- Apply the small-window separation directly to two geometric source
hits. The inputs are their actual integer witnesses and no residue labels. -/
theorem geometric_window_class {b U A m n : ℕ} (hb : 0<b) (flat : b ∣ U^2)
    {P Q : ℤ} {ε : ℝ}
    (left : |(P:ℝ)-(1+(U:ℝ))^m*((A:ℝ)/b)| ≤ ε)
    (right : |(Q:ℝ)-(1+(U:ℝ))^n*((A:ℝ)/b)| ≤ ε)
    (short : 2*(↑(b/b.gcd (U*A)) : ℝ)*ε < 1) :
    m ≡ n [MOD b/b.gcd (U*A)] := by
  let g := b.gcd (U*A)
  let D := b/g
  let L := (U*A)/g
  have gpos : 0<g := Nat.gcd_pos_of_pos_left _ hb
  have dpos : 0<D := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left ..)) gpos
  have reduced : D.Coprime L := Nat.coprime_div_gcd_div_gcd gpos
  have den : D*g=b := Nat.div_mul_cancel (Nat.gcd_dvd_left ..)
  have num : L*g=U*A := Nat.div_mul_cancel (Nat.gcd_dvd_right ..)
  have cross : U*A*D=L*b := by
    calc
      _ = (L*g)*D := by rw [num]
      _ = L*(D*g) := by ring
      _ = _ := by rw [den]
  have eqrat : (U:ℝ)*A/b=(L:ℝ)/D := by
    apply (div_eq_div_iff (by exact_mod_cast hb.ne') (by exact_mod_cast dpos.ne')).2
    exact_mod_cast cross
  have near (j : ℕ) (p : ℤ) (row : |(p:ℝ)-(1+(U:ℝ))^j*((A:ℝ)/b)| ≤ ε) :
      ∃ z : ℤ, |(A:ℝ)/b+(j:ℝ)*((L:ℝ)/D)-z| ≤ ε := by
    have fac : (b:ℤ) ∣ (U:ℤ)^2 := by exact_mod_cast flat
    obtain ⟨z, hz⟩ := geometric_source_phase (b := (b:ℤ)) (A := (A:ℤ))
      (by exact_mod_cast hb.ne') fac j p
    push_cast at hz
    rw [hz, eqrat, show (z:ℝ)-(A:ℝ)/b-(j:ℝ)*((L:ℝ)/D) =
      -((A:ℝ)/b+(j:ℝ)*((L:ℝ)/D)-z) by ring, abs_neg] at row
    exact ⟨z, row⟩
  obtain ⟨p,hp⟩ := near m P left
  obtain ⟨q,hq⟩ := near n Q right
  exact mesh_window_class dpos reduced.isCoprime (by exact_mod_cast hp)
    (by exact_mod_cast hq) short

/-- On a square-zero lift the order is exactly the reduced denominator
of its linear increment. -/
theorem square_zero_order {b : ℕ} (hb : 0<b) (u : ℕ) (flat : b ∣ u^2) :
    orderOf ((1+u : ℕ) : ZMod b) = b / b.gcd u := by
  have sqr : (u : ZMod b)^2=0 := by
    simpa only [Nat.cast_pow] using (ZMod.natCast_zmod_eq_zero_iff_dvd _ _).2 flat
  have iff (n : ℕ) : orderOf ((1+u : ℕ) : ZMod b) ∣ n ↔ b/b.gcd u ∣ n := by
    rw [orderOf_dvd_iff_pow_eq_one, cancelled_dvd _ _ _ hb]
    have lin := PrimeWindowHalfDen.affine_orbit (1+(u : ZMod b)) 1 (by simpa using sqr) n
    simp only [mul_one, add_sub_cancel_left] at lin
    push_cast
    rw [lin, add_eq_left]
    simpa only [Nat.cast_mul, mul_comm] using (ZMod.natCast_zmod_eq_zero_iff_dvd (u*n) b)
  exact Nat.dvd_antisymm ((iff _).mpr dvd_rfl) ((iff _).mp dvd_rfl)

/-- The two formulas for the exact period of the source increment. -/
theorem intercept_order_quotient {b s : ℕ} (hb : 0<b) (hs : s≠0) (v : ℕ)
    (flat : b ∣ (10^s-1)^2) :
    let bc := b/b.gcd v
    let L := b/b.gcd (10^s-1)
    let h := orderOf (10 : ZMod bc)
    h/h.gcd s = L/L.gcd v := by
  let bc := b/b.gcd v
  have bcpos : 0 < bc :=
    Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left b v)) (Nat.gcd_pos_of_pos_left _ hb)
  have fl : bc ∣ (10^s-1)^2 := (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left b v)).trans flat
  have prior := square_zero_order bcpos (10^s-1) fl
  have unit : 1 ≤ (10:ℕ)^s := Nat.one_le_pow _ _ (by decide)
  rw [show 1+((10:ℕ)^s-1)=10^s by omega, Nat.cast_pow] at prior
  norm_num1 at prior
  rw [orderOf_pow' _ hs] at prior
  exact prior.trans (successive_cancellation hb (10^s-1) v)

/-- Each gcd fibre consists of positive multiples of that divisor. Summing
the quotient budgets costs at most r per divisor of v. -/
theorem sum_gcd_labels (S : Finset ℕ) {v r : ℕ} (hv : 0<v)
    (labels : ∀ t ∈ S, 0<t ∧ t≤r) :
    ∑ t ∈ S, v.gcd t ≤ r*v.divisors.card := by
  have into (t : ℕ) (_ht : t ∈ S) : v.gcd t ∈ v.divisors :=
    Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left _ _, hv.ne'⟩
  rw [← sum_fiberwise_of_maps_to into (fun t => v.gcd t)]
  calc
    _ ≤ ∑ _d ∈ v.divisors, r := by
      apply sum_le_sum
      intro d hd
      let A := S.filter (fun t => v.gcd t=d)
      have dvd (t : ℕ) (ht : t∈A) : d∣t := by
        rw [← (mem_filter.mp ht).2]
        exact Nat.gcd_dvd_right _ _
      have cnt : A.card ≤ (Icc 1 (r/d)).card := by
        apply card_le_card_of_injOn (· / d)
        · intro t ht
          have bound := labels t (mem_filter.mp ht).1
          exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd bound.1 (dvd t ht))
            (Nat.pos_of_mem_divisors hd), Nat.div_le_div_right bound.2⟩
        · intro t ht t' ht' eq
          have h := Nat.div_mul_cancel (dvd t ht)
          have h' := Nat.div_mul_cancel (dvd t' ht')
          simp only at eq
          rw [eq, h'] at h
          exact h.symm
      have cr : A.card ≤ r/d := by simpa using cnt
      calc
        _ = ∑ _t ∈ A, d := by
          apply sum_congr rfl
          exact fun _ ht => (mem_filter.mp ht).2
        _ = A.card*d := by simp
        _ ≤ (r/d)*d := Nat.mul_le_mul_right _ cr
        _ ≤ r := Nat.div_mul_le_self _ _
    _ = _ := by simp [mul_comm]

/-- Distinct signed integer lifts in a closed real interval have the
sharp floor-plus-one capacity, regardless of the location of the cut. -/
theorem integer_interval_capacity {ι : Type*} (S : Finset ι) (z : ι → ℤ)
    (a b : ℝ) (inj : Set.InjOn z S)
    (inside : ∀ i ∈ S, a ≤ (z i : ℝ) ∧ (z i : ℝ) ≤ b) :
    S.card ≤ ⌊b-a⌋₊+1 := by
  let code (i : ι) := (z i-⌈a⌉).toNat
  have back (i : ι) (hi : i∈S) : (code i : ℤ) = z i-⌈a⌉ :=
    Int.toNat_of_nonneg (sub_nonneg.mpr (Int.ceil_le.mpr (inside i hi).1))
  have card : S.card ≤ (range (⌊b-a⌋₊+1)).card := by
    apply card_le_card_of_injOn code
    · intro i hi
      apply mem_range.mpr
      apply Nat.lt_succ_of_le
      apply Nat.le_floor
      have eq : (code i : ℝ) = (z i : ℝ)-(⌈a⌉ : ℤ) := by exact_mod_cast back i hi
      linarith [(inside i hi).2, Int.le_ceil a]
    · intro i hi j hj e
      apply inj hi hj
      have eq := congrArg (fun n : ℕ => (n : ℤ)) e
      change (code i : ℤ) = (code j : ℤ) at eq
      rw [back i hi, back j hj] at eq
      omega
  simpa using card

/-- A translated rational grid need not be coarser than the window.
Subtract each actual integer witness before counting, so a window
crossing zero on the circle incurs no extra endpoint term. -/
theorem affine_window_capacity {ι : Type*} (S : Finset ι) (v : ι → ℕ)
    {D : ℕ} {A : ℤ} {x ε : ℝ} (dp : 0<D) (cop : IsCoprime (D:ℤ) A)
    (distinct : ∀ i ∈ S, ∀ j ∈ S, v i ≡ v j [MOD D] → i=j)
    (hit : ∀ i ∈ S, ∃ p : ℤ, |x+(v i:ℝ)*((A:ℝ)/D)-p| ≤ ε) :
    S.card ≤ ⌊2*(D:ℝ)*ε⌋₊+1 := by
  classical
  have exists_witness (i : ι) : ∃ p : ℤ, i∈S → |x+(v i:ℝ)*((A:ℝ)/D)-p| ≤ ε := by
    by_cases h : i∈S
    · obtain ⟨p,hp⟩ := hit i h
      exact ⟨p, fun _ => hp⟩
    · exact ⟨0, fun hi => (h hi).elim⟩
  choose p hp using exists_witness
  let z (i : ι) : ℤ := (v i : ℤ)*A-(D:ℤ)*p i
  have dr : 0<(D:ℝ) := by exact_mod_cast dp
  have inj : Set.InjOn z S := by
    intro i hi j hj eq
    apply distinct i hi j hj
    apply Nat.modEq_iff_dvd.mpr
    apply cop.dvd_of_dvd_mul_right
    refine ⟨p j-p i, ?_⟩
    change (v i:ℤ)*A-(D:ℤ)*p i=(v j:ℤ)*A-(D:ℤ)*p j at eq
    linear_combination -eq
  have caps := integer_interval_capacity S z (-(D:ℝ)*x-D*ε) (-(D:ℝ)*x+D*ε) inj (by
    intro i hi
    have bound := mul_le_mul_of_nonneg_left (hp i hi) dr.le
    have id : (D:ℝ)*(x+(v i:ℝ)*((A:ℝ)/D)-p i)=(D:ℝ)*x+(z i:ℝ) := by
      dsimp [z]
      push_cast
      field_simp
      ring
    have ab : |(D:ℝ)*x+(z i:ℝ)| ≤ (D:ℝ)*ε := by
      rw [← id, abs_mul, abs_of_pos dr]
      exact bound
    obtain ⟨lo,hi'⟩ := abs_le.mp ab
    constructor <;> linarith)
  convert caps using 3
  ring

/-- Each complete quotient period contributes at most the grid capacity,
independently for each of the s source residues. -/
theorem block_window_capacity (S : Finset ℕ) {w s D : ℕ} (hs : 0<s) (hd : 0<D)
    (A : ℕ → ℤ) (x : ℕ → ℝ) (ε : ℝ)
    (reduced : ∀ j<s, IsCoprime (D:ℤ) (A j)) (span : ∀ i ∈ S, i<w)
    (hit : ∀ i ∈ S, ∃ p : ℤ, |x (i%s)+((i/s : ℕ):ℝ)*((A (i%s):ℝ)/D)-p| ≤ ε) :
    S.card ≤ s*(w/s/D+1)*(⌊2*(D:ℝ)*ε⌋₊+1) := by
  let code (i : ℕ) := (i%s, i/s/D)
  let blocks := range s ×ˢ range (w/s/D+1)
  have domain : Set.MapsTo code S blocks := by
    intro i hi
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ hs), mem_range.mpr
      (Nat.lt_succ_of_le (Nat.div_le_div_right (Nat.div_le_div_right (span i hi).le)))⟩
  rw [card_eq_sum_card_fiberwise domain]
  calc
    _ ≤ ∑ _k ∈ blocks, (⌊2*(D:ℝ)*ε⌋₊+1) := by
      apply sum_le_sum
      intro k hk
      have ks : k.1 < s := mem_range.mp (mem_product.mp hk).1
      apply affine_window_capacity _ (fun i => i/s) hd (reduced _ ks) (x := x k.1)
      · intro i hi j hj cong
        have ei : code i = k := (mem_filter.mp hi).2
        have ej : code j = k := (mem_filter.mp hj).2
        have rem : i%s=j%s := congrArg Prod.fst (ei.trans ej.symm)
        have div : i/s/D=j/s/D := congrArg Prod.snd (ei.trans ej.symm)
        have mod : i/s%D=j/s%D := cong
        have a := Nat.mod_add_div (i/s) D
        rw [mod, div, Nat.mod_add_div] at a
        have c := Nat.mod_add_div i s
        rw [rem, ← a, Nat.mod_add_div] at c
        exact c.symm
      · intro i hi
        have ei : code i = k := (mem_filter.mp hi).2
        have rem : i%s=k.1 := congrArg Prod.fst ei
        simpa only [←rem] using hit i (mem_filter.mp hi).1
    _ = _ := by simp [blocks]

end DecimalBlocks.PrimeWindowSourceOrder
