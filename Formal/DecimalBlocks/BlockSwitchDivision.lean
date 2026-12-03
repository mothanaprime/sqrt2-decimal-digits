import Mathlib.Tactic

namespace DecimalBlocks.BlockSwitchDivision

/-- At an input digit divisible by the divisor, the remainder is unchanged.
The stronger base congruence determines the quotient digit modulo p. -/
theorem divisible_digit {B p s b r r' t : ℕ} (hB : 0 < B) (hs : 0 < s)
    (hbase : p*s ∣ B-1) (hb : s ∣ b) (hr : r < s) (hr' : r' < s)
    (hstep : B*r+b = s*t+r') :
    r' = r ∧ t = (B-1)/s*r + b/s ∧ t%p = (b/s)%p := by
  obtain ⟨k,hk⟩ := hbase
  have hbase' : B = 1+p*s*k := by omega
  have hcoef : (B-1)/s = p*k := by
    calc
      (B-1)/s = (p*k*s)/s := by rw [hk]; congr 1; ring
      _ = p*k := Nat.mul_div_cancel _ hs
  have hnorm : B*r+b = r+s*(p*k*r+b/s) := by
    rw [hbase', Nat.mul_add, Nat.mul_div_cancel' hb]
    ring
  have eqn : r'+s*t = r+s*(p*k*r+b/s) := by
    rw [Nat.add_comm r', ← hstep, hnorm]
  have hrem := congrArg (fun a => a%s) eqn
  simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr', Nat.mod_eq_of_lt hr] at hrem
  have hquot := congrArg (fun a => a/s) eqn
  simp only [Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hr', Nat.div_eq_of_lt hr,
    Nat.zero_add] at hquot
  refine ⟨hrem, by simpa only [hcoef] using hquot, ?_⟩
  rw [hquot, show p*k*r+b/s = b/s+p*(k*r) by ring, Nat.add_mul_mod_self_left]

/-- Two adjacent equal input digits divisible by s yield equal output digits,
regardless of the remainder at entry to the pair. -/
theorem equal_neighbours {B p s b r₀ r₁ r₂ t₀ t₁ : ℕ}
    (hB : 0 < B) (hs : 0 < s) (hbase : p*s ∣ B-1) (hb : s ∣ b)
    (hr₀ : r₀ < s) (hr₁ : r₁ < s) (hr₂ : r₂ < s)
    (h₀ : B*r₀+b = s*t₀+r₁) (h₁ : B*r₁+b = s*t₁+r₂) : t₀=t₁ := by
  obtain ⟨heq, left, _⟩ := divisible_digit hB hs hbase hb hr₀ hr₁ h₀
  obtain ⟨_, right, _⟩ := divisible_digit hB hs hbase hb hr₁ hr₂ h₁
  rw [left, right, heq]

/-- A switch in the output is charged either to an input switch or to
a failure of divisibility at the first position of that pair. The finite
set of starting positions may be any window, including the empty one. -/
theorem switch_budget {B p s : ℕ} (hB : 0 < B) (hs : 0 < s) (hbase : p*s ∣ B-1)
    (b r t : ℕ → ℕ) (hr : ∀ i, r i < s)
    (step : ∀ i, B*r i+b i = s*t i+r (i+1)) (I : Finset ℕ) :
    (I.filter (fun i => t i ≠ t (i+1))).card ≤
    (I.filter (fun i => b i ≠ b (i+1))).card + (I.filter (fun i => ¬s ∣ b i)).card := by
  apply le_trans _ (Finset.card_union_le _ _)
  apply Finset.card_le_card
  intro i hi
  obtain ⟨hiI, hswt⟩ := Finset.mem_filter.mp hi
  by_cases heq : b i = b (i+1)
  · apply Finset.mem_union_right
    apply Finset.mem_filter.mpr
    refine ⟨hiI,fun hd => hswt ?_⟩
    exact equal_neighbours hB hs hbase hd (hr i) (hr (i+1)) (hr (i+1+1)) (step i)
      (by simpa only [heq] using step (i+1))
  · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hiI,heq⟩)

/-- Number of active layers strictly before index n. -/
def activeCount (active : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | n + 1 => activeCount active n + if active n then 1 else 0

/-- Uniform coefficient for either choice at any of the first n layers. -/
def layerBound (A C : ℝ) (q : ℕ) : ℕ → ℝ
  | 0 => A
  | n + 1 =>
    C * (1 + layerBound A C q n)^q + layerBound A C q n + C

private theorem layerBound_nonneg {A C : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (q n : ℕ) :
    0 ≤ layerBound A C q n := by
  induction n with
  | zero => exact hA
  | succ n ih =>
    simp only [layerBound]
    positivity

/-- An active layer raises the exponent by a factor q. An inactive layer only
increases the coefficient. All finite windows and every mask share the same
coefficient at a fixed depth. -/
theorem layer_growth {A C K : ℝ} {q m : ℕ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 ≤ K)
    (hq : 2 ≤ q) (active : ℕ → Bool) (E : ℕ → ℝ) (hE : ∀ j, 0 ≤ E j)
    (hinit : E 0 ≤ A)
    (hopen : ∀ j < m, active j = true → E (j+1) ≤ C * (1+K+E j)^q)
    (hclosed : ∀ j < m, active j = false → E (j+1) ≤ E j + C * (1+K)) :
    E m ≤ layerBound A C q m * (1+K)^(q^(activeCount active m)) := by
  have ind : ∀ j ≤ m, E j ≤ layerBound A C q j * (1+K)^(q^(activeCount active j)) := by
    intro j
    induction j with
    | zero =>
      intro _
      simp only [activeCount, pow_zero, pow_one, layerBound]
      nlinarith only [hinit, mul_nonneg hA hK]
    | succ j ih =>
      intro hj
      have hjm : j < m := by omega
      have prev := ih (Nat.le_of_lt hjm)
      let Y := (1+K)^(q^(activeCount active j))
      let c := layerBound A C q j
      change E j ≤ c * Y at prev
      have hc : 0 ≤ c := layerBound_nonneg hA hC q j
      have hY : 1+K ≤ Y := by
        have hp : 0 < q^(activeCount active j) := pow_pos (by omega) _
        exact (le_of_eq (pow_one (1+K)).symm).trans
          (pow_le_pow_right₀ (by linarith) (show 1 ≤ q^(activeCount active j) from hp))
      have hY0 : 0 ≤ Y := by linarith
      have hterm : 0 ≤ C * (1+c)^q := by positivity
      cases ha : active j with
      | false =>
        have hnext : activeCount active (j+1) = activeCount active j := by
          simp [activeCount, ha]
        rw [hnext]
        change E (j+1) ≤ (C*(1+c)^q+c+C)*Y
        calc
          E (j+1) ≤ E j + C*(1+K) := hclosed j hjm ha
          _ ≤ (c+C)*Y := by nlinarith only [prev, mul_le_mul_of_nonneg_left hY hC]
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hterm]) hY0
      | true =>
        have hpows : Y^q = (1+K)^(q^(activeCount active (j+1))) := by
          dsimp [Y]
          rw [← pow_mul]
          simp [activeCount, ha, pow_succ]
        have hsum : 1+K+E j ≤ (1+c)*Y := by nlinarith only [hY, prev]
        have hlow : 0 ≤ 1+K+E j := by linarith only [hK,hE j]
        rw [← hpows]
        change E (j+1) ≤ (C*(1+c)^q+c+C)*Y^q
        calc
          E (j+1) ≤ C*(1+K+E j)^q := hopen j hjm ha
          _ ≤ C*((1+c)*Y)^q :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlow hsum _) hC
          _ = (C*(1+c)^q)*Y^q := by rw [mul_pow]; ring
          _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith only [hc,hC]) (pow_nonneg hY0 q)
  exact ind m le_rfl

/-- Among N adjacent pairs of gaps, each change touches an exceptional gap,
and any exceptional gap belongs to at most two pairs. -/
theorem gap_switches_le_twice_exceptions {α : Type*} [DecidableEq α] (gap : ℕ → α)
    (g : α) (N : ℕ) :
    ((Finset.range N).filter (fun i => gap i ≠ gap (i+1))).card ≤
      2 * ((Finset.range (N+1)).filter (fun i => gap i ≠ g)).card := by
  let W := (Finset.range (N+1)).filter (fun i => gap i ≠ g)
  let L := (Finset.range N).filter (fun i => gap i ≠ g)
  let R := (Finset.range N).filter (fun i => gap (i+1) ≠ g)
  have cover : (Finset.range N).filter (fun i => gap i ≠ gap (i+1)) ⊆ L ∪ R := by
    intro i hi
    obtain ⟨hI, hneq⟩ := Finset.mem_filter.mp hi
    by_cases hg : gap i = g
    · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hI,fun heq => hneq (hg.trans heq.symm)⟩)
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hI,hg⟩)
  have hL : L.card ≤ W.card := by
    apply Finset.card_le_card
    intro i hi
    obtain ⟨hI, hexc⟩ := Finset.mem_filter.mp hi
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_lt (Finset.mem_range.mp hI)), hexc⟩
  have hR : R.card ≤ W.card := by
    apply Finset.card_le_card_of_injOn (fun i => i+1)
    · intro i hi
      obtain ⟨hI, hexc⟩ := Finset.mem_filter.mp hi
      exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.succ_lt_succ (Finset.mem_range.mp hI)),hexc⟩
    · intro i _ j _ h
      exact Nat.add_right_cancel h
  have hcard := (Finset.card_le_card cover).trans (Finset.card_union_le L R)
  change _ ≤ 2 * W.card
  omega

end DecimalBlocks.BlockSwitchDivision
