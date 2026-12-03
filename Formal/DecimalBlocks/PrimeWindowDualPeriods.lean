import DecimalBlocks.PrimeWindowSourceOrder
import DecimalBlocks.PrimeWindowRampFactors

namespace DecimalBlocks.PrimeWindowDualPeriods

open Finset

private theorem repunit_order {m n : ℕ} :
    m ∣ 10^n-1 ↔ orderOf (10 : ZMod m) ∣ n := by
  rw [orderOf_dvd_iff_pow_eq_one, ← ZMod.natCast_zmod_eq_zero_iff_dvd,
    Nat.cast_sub (Nat.one_le_pow _ _ (by decide)), Nat.cast_pow, Nat.cast_one]
  exact sub_eq_zero

/-- The multiplicative order of the reduced rational intercept denominator. -/
noncomputable def phaseOrder (b t : ℕ) :=
  orderOf (10 : ZMod (b/b.gcd (10^t-1)))

theorem phaseOrder_iff {b : ℕ} (hb : 0<b) (t h : ℕ) :
    phaseOrder b t ∣ h ↔ b ∣ (10^t-1)*(10^h-1) := by
  rw [phaseOrder, ← repunit_order]
  constructor
  · rintro ⟨a,ha⟩
    obtain ⟨c,hc⟩ := Nat.gcd_dvd_right b (10^t-1)
    refine ⟨c*a, ?_⟩
    rw [ha]
    calc
      (10^t-1)*(b/b.gcd (10^t-1)*a) =
          ((b.gcd (10^t-1))*(b/b.gcd (10^t-1)))*(c*a) := by
        conv_lhs => lhs; rw [hc]
        ring
      _ = _ := by rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  · exact PrimeWindowRampFactors.quotient_dvd hb

theorem mutual_divisibility {b : ℕ} (hb : 0<b) (t h : ℕ) :
    phaseOrder b t ∣ h ↔ phaseOrder b h ∣ t := by
  rw [phaseOrder_iff hb, phaseOrder_iff hb, mul_comm]

/-- Every realized phase order h belongs to a mutual pair g=f(h), h=f(g). -/
theorem dual_pair {b : ℕ} (hb : 0<b) (t : ℕ) :
    let h := phaseOrder b t
    let g := phaseOrder b h
    g ∣ t ∧ phaseOrder b g = h ∧ b ∣ (10^g-1)*(10^h-1) := by
  let f := phaseOrder b
  have contract (a : ℕ) : f (f a) ∣ a := (mutual_divisibility hb a (f a)).mp dvd_rfl
  have eq : f (f (f t)) = f t := Nat.dvd_antisymm (contract (f t))
    ((mutual_divisibility hb t (f (f (f t)))).mpr ((contract (f (f t))).trans (contract t)))
  exact ⟨contract t, eq, (phaseOrder_iff hb _ _).mp (dvd_of_eq eq)⟩

/-- Once λ divides the repunit of v, only gcd(v,t) matters to its
increment denominator. -/
theorem projected_gcd {L v : ℕ} (fac : L ∣ (10:ℕ)^v-1) (t : ℕ) :
    L.gcd (10^t-1) = L.gcd (10^(v.gcd t)-1) := by
  rw [← Nat.pow_sub_one_gcd_pow_sub_one 10 v t, ← Nat.gcd_assoc, Nat.gcd_eq_left fac]

/-- The full set of possible intercept periods in one block has only
τ(s)τ(v) elements, even when the lift denominator itself is huge. -/
theorem phase_period_count (T : Finset ℕ) {s v L : ℕ} (hs : 0<s) (hv : 0<v)
    (fac : L ∣ (10:ℕ)^v-1) (h : ℕ → ℕ)
    (den : ∀ t ∈ T, h t / (h t).gcd s = L / L.gcd (10^t-1)) :
    (T.image h).card ≤ s.divisors.card*v.divisors.card := by
  let F (a : ℕ × ℕ) := a.1*(L/L.gcd (10^a.2-1))
  have sub : T.image h ⊆ (s.divisors ×ˢ v.divisors).image F := by
    intro j hj
    obtain ⟨t,ht,rfl⟩ := mem_image.mp hj
    refine mem_image.mpr ⟨((h t).gcd s,v.gcd t), mem_product.mpr
      ⟨Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_right ..,hs.ne'⟩,
        Nat.mem_divisors.mpr ⟨Nat.gcd_dvd_left ..,hv.ne'⟩⟩, ?_⟩
    dsimp [F]
    rw [← projected_gcd fac, ← den t ht, Nat.mul_div_cancel' (Nat.gcd_dvd_left ..)]
  simpa using (card_le_card sub).trans card_image_le

/-- A repunit-product certificate bounds the product of the original
canonical orders s and v. The bound keeps their common prime factors. -/
theorem canonical_product {b s L g h : ℕ} (hs : 0<s) (hL : 0<L)
    (hg : 0<g) (hh : 0<h) (halfOrder : s ∣ g.lcm h)
    (whole : orderOf (10 : ZMod b) = s*L)
    (fac : b ∣ (10^g-1)*(10^h-1)) :
    s*orderOf (10 : ZMod L) ≤ g*h := by
  let d := g.gcd h
  have dp : 0<d := Nat.gcd_pos_of_pos_left _ hg
  obtain ⟨k,hk⟩ := halfOrder
  have kp : 0<k := by
    have lpos : 0<g.lcm h := Nat.lcm_pos hg hh
    rw [hk] at lpos
    exact Nat.pos_of_mul_pos_left lpos
  have period := PrimeWindowRampFactors.product_period fac
  rw [whole,hk,mul_assoc] at period
  have raw := Nat.dvd_of_mul_dvd_mul_left hs period
  have den := PrimeWindowRampFactors.quotient_dvd (c := 10^d-1) hL
    (by simpa [d,mul_comm] using raw : L ∣ (10^d-1)*k)
  let v := orderOf (10 : ZMod L)
  have ord : v/(v.gcd d) ≤ L/L.gcd (10^d-1) := by
    simpa [v] using PrimeWindowSourceOrder.decimal_order_quotient (q := 1) (t := d)
      hL (by simpa using dp.ne') (by simp)
  have small := ord.trans (Nat.le_of_dvd kp den)
  calc
    s*v = s*((v/v.gcd d)*v.gcd d) := by rw [Nat.div_mul_cancel (Nat.gcd_dvd_left ..)]
    _ ≤ s*(k*d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul small
      (Nat.le_of_dvd dp (Nat.gcd_dvd_right v d)))
    _ = d*(g.lcm h) := by rw [hk]; ring
    _ = g*h := Nat.gcd_mul_lcm g h

/-- The part of the ordinary period left after the lcm is removed divides
the repunit on the gcd with the smaller canonical order v. -/
theorem common_period_factor {p s L l d v : ℕ} (sp : 0<s) (lp : 0<l)
    (whole : p=s*L) (sl : s∣l) (fac : l∣p) (period : p∣l*(10^d-1))
    (lift : L∣10^v-1) : p/l∣10^(v.gcd d)-1 := by
  have base := Nat.mul_div_cancel' fac
  have ud : p/l∣10^d-1 := Nat.dvd_of_mul_dvd_mul_left lp (by rwa [base])
  obtain ⟨k,hk⟩ := sl
  have lv : p/l∣L := by
    refine ⟨k, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left sp
    calc
      s*L = p := whole.symm
      _ = l*(p/l) := base.symm
      _ = s*(p/l*k) := by rw [hk]; ring
  rw [← Nat.pow_sub_one_gcd_pow_sub_one 10 v d]
  exact Nat.dvd_gcd (lv.trans lift) ud

/-- Counting a fixed mutual period pair keeps both savings: every tag
is a positive multiple of g, and its h-period bound is paid just once. -/
theorem fixed_period_rows (rows : Finset (ℕ × ℕ)) {g h r W J : ℕ} (gpos : 0<g)
    (label : ∀ z ∈ rows, 0<z.2 ∧ z.2≤r ∧ g∣z.2)
    (time : ∀ t : ℕ, (rows.filter (fun z => z.2=t)).card ≤ J*(W/h+1)) :
    rows.card ≤ (r/g)*(J*(W/h+1)) := by
  let T := rows.image Prod.snd
  have valid (t : ℕ) (ht : t∈T) : 0<t ∧ t≤r ∧ g∣t := by
    obtain ⟨z,hz,rfl⟩ := mem_image.mp ht
    exact label z hz
  have bound : T.card ≤ (Icc 1 (r/g)).card := by
    apply card_le_card_of_injOn (· / g)
    · intro t ht
      obtain ⟨tp,small,fac⟩ := valid t ht
      exact mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd tp fac) gpos, Nat.div_le_div_right small⟩
    · intro t ht u hu eq
      have t1 := Nat.div_mul_cancel (valid t ht).2.2
      have t2 := Nat.div_mul_cancel (valid u hu).2.2
      change t/g=u/g at eq
      rw [eq,t2] at t1
      exact t1.symm
  have cnt : T.card≤r/g := by simpa using bound
  have into : Set.MapsTo (fun z : ℕ × ℕ => z.2) (rows : Set (ℕ × ℕ)) (T : Set ℕ) := by
    intro z hz
    exact mem_image.mpr ⟨z,hz,rfl⟩
  calc
    rows.card = _ := card_eq_sum_card_fiberwise into
    _ ≤ ∑ _t ∈ T, J*(W/h+1) := sum_le_sum (fun t _ => time t)
    _ = T.card*(J*(W/h+1)) := by simp
    _ ≤ _ := Nat.mul_le_mul_right _ cnt

end DecimalBlocks.PrimeWindowDualPeriods
