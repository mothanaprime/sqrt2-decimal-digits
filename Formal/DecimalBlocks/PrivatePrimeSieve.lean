import DecimalBlocks.PrimeStrideArithmetic

namespace DecimalBlocks.PrivatePrimeSieve

open DecimalBlocks.PrimeStrideArithmetic

/-- Modulo the next decimal digit a Pell unit with exactly the prescribed
decimal divisibility traverses all transverse classes, up to a unit scalar.
The exponent of the supplied unit lies between one and ten. -/
theorem decimal_lift {f w v : ℤ} {z u : ℤ√2}
    (hf : (f : ZMod 10) = 0) (hz : z.im = f*w) (hu : u.im = f*v)
    (ha : IsUnit ((z.re : ZMod 10)*(v : ZMod 10)))
    (target : ZMod 10) :
    ∃ n < 10, ∃ y : ℤ, (z*u^(n+1)).im = f*y ∧
      (y : ZMod 10) = (u.re : ZMod 10)^n * target := by
  obtain ⟨a, hval⟩ := ha
  let x := (target-(w : ZMod 10)*(u.re : ZMod 10)) *
    (↑(a⁻¹) : ZMod 10) - 1
  have hx : (x.val : ZMod 10) = x := ZMod.natCast_zmod_val x
  have hchoice : (w : ZMod 10)*(u.re : ZMod 10) +
      ((x.val : ZMod 10)+1)*((z.re : ZMod 10)*(v : ZMod 10)) = target := by
    rw [hx, ← hval]
    dsimp [x]
    rw [sub_add_cancel, mul_assoc, Units.inv_mul, mul_one]
    ring
  have hui : (u.im : ZMod 10) = 0 := by simp [hu,hf]
  obtain ⟨b, hb, hbmod⟩ := power_im_mod u hui x.val
  refine ⟨x.val, x.val_lt, z.re*v*b + w*(u^(x.val+1)).re, ?_, ?_⟩
  · rw [Zsqrtd.mul_im,hb,hu,hz]
    ring
  · push_cast
    rw [hbmod,power_re_mod u hui,pow_succ,←hchoice]
    ring

/-- A zero next digit raises the conductor by a factor of ten. -/
theorem lift_divisibility {f w v : ℤ} {z u : ℤ√2}
    (hf : (f : ZMod 10) = 0) (hz : z.im = f*w) (hu : u.im = f*v)
    (ha : IsUnit ((z.re : ZMod 10)*(v : ZMod 10))) :
    ∃ n < 10, (10*f) ∣ (z*u^(n+1)).im := by
  obtain ⟨n, hn, y, hy, hy0⟩ := decimal_lift hf hz hu ha 0
  rw [mul_zero] at hy0
  obtain ⟨b,hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd y 10).mp hy0
  exact ⟨n, hn, b, by rw [hy,hb]; ring⟩

/-- A unit next digit retains the exact 2-adic and 5-adic valuations. -/
theorem lift_exact {f w v : ℤ} {z u : ℤ√2}
    (hf : (f : ZMod 10) = 0) (hz : z.im = f*w) (hu : u.im = f*v)
    (ha : IsUnit ((z.re : ZMod 10)*(v : ZMod 10)))
    (hc : IsUnit (u.re : ZMod 10)) :
    ∃ n < 10, ∃ y : ℤ, (z*u^(n+1)).im = f*y ∧ IsUnit (y : ZMod 10) := by
  obtain ⟨n, hn, y, hy, hym⟩ := decimal_lift hf hz hu ha 1
  exact ⟨n, hn, y, hy, by rw [hym,mul_one]; exact hc.pow _⟩


/-- Exact divisibility of a unit's imaginary coordinate at a decimal level. -/
def DecimalLayer (f : ℤ) (u : ℤ√2) : Prop :=
  IsUnit (u.re : ZMod 10) ∧ ∃ v : ℤ, u.im = f*v ∧ IsUnit (v : ZMod 10)

/-- Raising the unit to the tenth moves one exact layer higher. -/
theorem next_layer {f : ℤ} {u : ℤ√2} (hf : (10 : ℤ) ∣ f)
    (h : DecimalLayer f u) : DecimalLayer (10*f) (u^10) := by
  obtain ⟨g,rfl⟩ := hf
  obtain ⟨hc,v,hv,hvunit⟩ := h
  have h10 : (10 : ZMod 10) = 0 := by decide
  have hui : (u.im : ZMod 10) = 0 := by simp [hv,h10]
  let c := u.re
  let w := v * (c^9 + 10*(240*g^2*c^7*v^2 + 100800*g^4*c^5*v^4 +
      9600000*g^6*c^3*v^6 + 160000000*g^8*c*v^8))
  refine ⟨?_,w,?_,?_⟩
  · rw [power_re_mod u hui]
    exact hc.pow _
  · simp only [pow_succ,Zsqrtd.mul_im,Zsqrtd.mul_re,Zsqrtd.one_re,
      Zsqrtd.one_im,pow_zero,one_mul,mul_one,zero_mul,mul_zero,zero_add,add_zero,hv]
    dsimp [w,c]
    ring
  · have hwm : (w : ZMod 10) = (v : ZMod 10)*(u.re : ZMod 10)^9 := by
      dsimp [w,c]
      push_cast
      simp [h10]
    rw [hwm]
    exact hvunit.mul (hc.pow _)

/-- All higher exact layers on the same unit orbit. -/
theorem all_layers {f : ℤ} {u : ℤ√2} (hf : (10 : ℤ) ∣ f)
    (h : DecimalLayer f u) (j : ℕ) : DecimalLayer (10^j*f) (u^(10^j)) := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have hj := next_layer (dvd_mul_of_dvd_right hf ((10:ℤ)^j)) ih
    rw [pow_succ (10:ℕ),pow_mul]
    convert hj using 1
    ring

/-- Starting from a point primitive at 2 and 5 in the conductor f, every
higher decimal conductor has a point in its orbit with both valuations exact. -/
theorem exact_representative_at_every_level {f : ℤ} {u z : ℤ√2}
    (hf : (10 : ℤ) ∣ f) (h : DecimalLayer f u) (hz : f ∣ z.im)
    (ha : IsUnit (z.re : ZMod 10)) (j : ℕ) :
    ∃ m : ℕ, ∃ y : ℤ, (z*u^m).im = (10^j*f)*y ∧ IsUnit (y : ZMod 10) := by
  have climb (k : ℕ) : ∃ m : ℕ, (10^k*f) ∣ (z*u^m).im ∧
      IsUnit ((z*u^m).re : ZMod 10) := by
    induction k with
    | zero => exact ⟨0,by simpa using hz,by simpa using ha⟩
    | succ k ih =>
      obtain ⟨m,⟨w,hw⟩,hm⟩ := ih
      obtain ⟨hc,v,hv,hvunit⟩ := all_layers hf h k
      have hf0 : (((10:ℤ)^k*f : ℤ) : ZMod 10) = 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mpr (dvd_mul_of_dvd_right hf _)
      have hu0 : (((u^(10^k)).im : ℤ) : ZMod 10) = 0 := by simp [hv,hf0]
      obtain ⟨n,_,hn⟩ := lift_divisibility hf0 hw hv (hm.mul hvunit)
      have hprod : z*u^(m+10^k*(n+1)) = (z*u^m)*(u^(10^k))^(n+1) := by
        rw [pow_add,pow_mul,mul_assoc]
      refine ⟨m+10^k*(n+1),?_,?_⟩
      · rw [hprod]
        convert hn using 1
        ring
      · rw [hprod,Zsqrtd.mul_re]
        push_cast
        rw [hw]
        push_cast
        rw [power_re_mod _ hu0]
        have hfcast : (f : ZMod 10) = 0 :=
          (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mpr hf
        simpa [hfcast] using hm.mul (hc.pow (n+1))
  obtain ⟨m,⟨w,hw⟩,hm⟩ := climb j
  obtain ⟨hc,v,hv,hvunit⟩ := all_layers hf h j
  have hf0 : (((10:ℤ)^j*f : ℤ) : ZMod 10) = 0 :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 10).mpr (dvd_mul_of_dvd_right hf _)
  obtain ⟨n,_,y,hy,hyunit⟩ := lift_exact hf0 hw hv (hm.mul hvunit) hc
  exact ⟨m+10^j*(n+1),y,by rwa [pow_add,pow_mul,← mul_assoc],hyunit⟩

end DecimalBlocks.PrivatePrimeSieve
