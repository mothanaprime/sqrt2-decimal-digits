import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace DecimalBlocks.PrimeWindowCommonKernel

open Polynomial

/-- The short geometric factor is an actual divisor of the original group
repunit. Its denominator-cleared residue at zero is independent of the label
as soon as e*m is at least the common depth b. -/
theorem geometric_factor_bridge {R : Type*} [CommRing R] (x : R) (e m b : ℕ)
    (depth : b ≤ e*m) :
    (∑ j ∈ Finset.range m, (x^e)^j) ∣ x^(e*m)-1 ∧
    x^b ∣ (1-x^e)*(∑ j ∈ Finset.range m, (x^e)^j) - 1 := by
  have rep := geom_sum_mul (x^e) m
  rw [← pow_mul] at rep
  refine ⟨⟨x^e-1, rep.symm⟩, ?_⟩
  have id : (1-x^e)*(∑ j ∈ Finset.range m, (x^e)^j) - 1 = -(x^(e*m)) := by
    linear_combination -rep
  rw [id, dvd_neg]
  exact pow_dvd_pow x depth

/-- The two polynomial congruences give one integer congruence, without
inverting any Taylor coefficient at the common modulus. -/
theorem evaluate_joint_divisibility (P Q : ℤ[X]) (x : ℤ) (b h : ℕ)
    (zeroJet : X^b ∣ P-Q) (oneJet : (X-1)^h ∣ P-Q) :
    x^b * (x-1)^h ∣ P.eval x - Q.eval x := by
  obtain ⟨U,hu⟩ := zeroJet
  obtain ⟨V,hv⟩ := oneJet
  have cop : IsCoprime x (x-1) := ⟨1,-1,by ring⟩
  apply (cop.pow (m := b) (n := h)).mul_dvd
  · refine ⟨U.eval x, ?_⟩
    simpa using congrArg (fun W : ℤ[X] => W.eval x) hu
  · refine ⟨V.eval x, ?_⟩
    simpa using congrArg (fun W : ℤ[X] => W.eval x) hv

/-- Positive products below the private prime retain their distinct values. -/
theorem small_nat_cast_injective {p a b : ℕ} (ha : a < p) (hb : b < p)
    (eqv : (a : ZMod p) = (b : ZMod p)) : a = b := by
  have h := congrArg ZMod.val eqv
  simpa [ZMod.val_natCast, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

/-- Translate one common residue fiber to the kernel. Its private images
remain disjoint, irrespective of the orders of the two ambient groups. -/
theorem fiber_le_private_kernel {G C P : Type*} [CommGroup G] [Group C] [Group P]
    [Finite P] (common : G →* C) (priv : G →* P) (S : Finset G)
    (nonempty : S.Nonempty) (same : ∀ x ∈ S, ∀ y ∈ S, common x = common y)
    (dist : Set.InjOn priv S) : S.card ≤ Nat.card (common.ker.map priv) := by
  classical
  obtain ⟨u,hu⟩ := nonempty
  let f : {x // x ∈ S} → common.ker.map priv := fun x =>
    ⟨priv (x.val / u), ⟨x.val/u, by
      change common (x.val / u) = 1
      rw [_root_.map_div, same x.val x.property u hu]
      simp, rfl⟩⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    apply dist x.property y.property
    have hh := congrArg Subtype.val h
    change priv (x.val / u) = priv (y.val / u) at hh
    simpa only [_root_.map_div, div_left_inj] using hh
  simpa using Nat.card_le_card_of_injective f hf

/-- A moment-class count can be used directly before normalizing by one
representative. No pairwise independence assumption enters this bound. -/
theorem bucket_kernel_lower {G C P B : Type*} [CommGroup G] [Group C]
    [Group P] [Finite P] [DecidableEq B] (common : G →* C) (priv : G →* P)
    (S : Finset G) (buckets : Finset B) (key : G → B) (n : ℕ)
    (maps : ∀ x ∈ S, key x ∈ buckets) (budget : buckets.card*n < S.card)
    (same : ∀ x ∈ S, ∀ y ∈ S, key x = key y → common x = common y)
    (dist : Set.InjOn priv S) : n < Nat.card (common.ker.map priv) := by
  classical
  obtain ⟨b,_,hb⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to maps budget
  let T := S.filter (fun x => key x = b)
  have large : n < T.card := hb
  have ht : T.Nonempty := Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  have incl : (T : Set G) ⊆ S := fun x hx => (Finset.mem_filter.mp hx).1
  apply large.trans_le (fiber_le_private_kernel common priv T ht ?_ (dist.mono incl))
  intro x hx y hy
  obtain ⟨hx,kx⟩ := Finset.mem_filter.mp hx
  obtain ⟨hy,ky⟩ := Finset.mem_filter.mp hy
  exact same x hx y hy (kx.trans ky.symm)

end DecimalBlocks.PrimeWindowCommonKernel
