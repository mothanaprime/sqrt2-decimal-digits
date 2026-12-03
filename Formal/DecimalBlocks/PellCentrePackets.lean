import DecimalBlocks.WordTripleOrbit

namespace DecimalBlocks.PellCentrePackets

/-- Compare two chosen centres for the same left word after clearing the
denominators. The rational translations have been absorbed in u and v. -/
theorem clear_centres (a x δ : ℝ) (q r : ℕ) (f g u v : ℤ)
    (hf : |(q:ℝ)*a - f*x - u| ≤ q*δ)
    (hg : |(r:ℝ)*a - g*x - v| ≤ r*δ) :
    |(((r:ℤ)*f - q*g : ℤ):ℝ)*x - ((q*v-r*u : ℤ):ℝ)| ≤ 2*q*r*δ := by
  push_cast
  rw [show (((r:ℝ)*f-q*g)*x-((q:ℝ)*v-r*u)) =
      q*((r:ℝ)*a-g*x-v) - r*((q:ℝ)*a-f*x-u) by ring]
  apply (abs_sub _ _).trans
  simp only [abs_mul, abs_of_nonneg (show (0:ℝ) ≤ q by positivity),
    abs_of_nonneg (show (0:ℝ) ≤ r by positivity)]
  calc
    _ ≤ (q:ℝ)*(r*δ) + r*(q*δ) := add_le_add
      (mul_le_mul_of_nonneg_left hg (by positivity))
      (mul_le_mul_of_nonneg_left hf (by positivity))
    _ = _ := by ring

/-- At most one input in a fixed rich sum fibre has zero slope difference.
If a left word covers at most M other inputs, this counts all rich inputs. -/
theorem rich_packet_bound {E Z A : Type*} [DecidableEq Z] [DecidableEq A]
    (edges : Finset E) (targets : Finset Z) (words : Finset A)
    (target : E → Z) (word : E → A) (regular : E → Prop) [DecidablePred regular]
    (hz : ∀ e ∈ edges, target e ∈ targets) (ha : ∀ e ∈ edges, word e ∈ words)
    (rich : ∀ z ∈ targets, 3 ≤ (edges.filter (fun e => target e = z)).card)
    (exc : ∀ z ∈ targets, ((edges.filter (fun e => target e = z)).filter
      (fun e => ¬regular e)).card ≤ 1) (M : ℕ)
    (cap : ∀ a ∈ words, ((edges.filter regular).filter (fun e => word e = a)).card ≤ M) :
    2 * edges.card ≤ 3 * (M * words.card) := by
  classical
  have covers (e) (he : e ∈ edges.filter regular) := hz e (Finset.mem_filter.mp he).1
  have per (z) (h : z ∈ targets) :
      2 * (edges.filter (fun e => target e = z)).card ≤
      3 * ((edges.filter regular).filter (fun e => target e = z)).card := by
    have total := Finset.filter_card_add_filter_neg_card_eq_card
      (s := edges.filter (fun e => target e = z)) regular
    have h1 := rich z h
    have h2 := exc z h
    have swap : ((edges.filter regular).filter (fun e => target e = z)) =
        ((edges.filter (fun e => target e = z)).filter regular) := by
      ext e
      simp [and_assoc, and_left_comm, and_comm]
    rw [swap]
    omega
  have sum := Finset.sum_le_sum per
  rw [← Finset.mul_sum, ← Finset.mul_sum, ← Finset.card_eq_sum_card_fiberwise hz,
    ← Finset.card_eq_sum_card_fiberwise covers] at sum
  have byWord := Finset.card_le_mul_card_image_of_maps_to (f := word)
    (s := edges.filter regular) (t := words)
    (fun e he => ha e (Finset.mem_filter.mp he).1) M cap
  exact sum.trans (by nlinarith)

end DecimalBlocks.PellCentrePackets
