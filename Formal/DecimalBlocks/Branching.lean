import DecimalBlocks.ForcingCriterion
import Mathlib.Data.Rat.Encodable
import Mathlib.Topology.Instances.Real.Lemmas

namespace DecimalBlocks

theorem decimalTail_add (x : ℝ) (a b : ℕ) :
    decimalTail x (a+b) = decimalTail (decimalTail x a) b := by
  unfold decimalTail
  have h : (10 : ℝ)^(a+b)*x = (10 : ℝ)^b * Int.fract ((10 : ℝ)^a*x) +
      (((10 : ℤ)^b * ⌊(10 : ℝ)^a*x⌋ : ℤ) : ℝ) := by
    simp only [Int.fract, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, pow_add]
    ring
  rw [h, Int.fract_add_intCast]

/-- Finite cylinders for any prescribed binary return itinerary. -/
private def cyl (I : Set ℝ) (g : Bool → ℝ → ℝ) : ℕ → (ℕ → Bool) → Set ℝ
  | 0, _ => I
  | n+1, bits => g (bits 0) '' cyl I g n (fun j => bits (j+1))

private theorem cyl_inside (I : Set ℝ) (g : Bool → ℝ → ℝ)
    (into : ∀ c, Set.MapsTo (g c) I I) (n : ℕ) (bits : ℕ → Bool) :
    cyl I g n bits ⊆ I := by
  induction n generalizing bits with
  | zero => exact fun _ h => h
  | succ n ih =>
    rintro _ ⟨z,hz,rfl⟩
    exact into _ (ih _ hz)

private theorem cyl_nested (I : Set ℝ) (g : Bool → ℝ → ℝ)
    (into : ∀ c, Set.MapsTo (g c) I I) (n : ℕ) (bits : ℕ → Bool) :
    cyl I g (n+1) bits ⊆ cyl I g n bits := by
  induction n generalizing bits with
  | zero => exact cyl_inside I g into 1 bits
  | succ n ih => exact Set.image_mono (ih _)

private theorem cyl_compact (I : Set ℝ) (g : Bool → ℝ → ℝ) (hI : IsCompact I)
    (into : ∀ c, Set.MapsTo (g c) I I) (cont : ∀ c, ContinuousOn (g c) I)
    (n : ℕ) (bits : ℕ → Bool) : IsCompact (cyl I g n bits) := by
  induction n generalizing bits with
  | zero => exact hI
  | succ n ih => exact (ih _).image_of_continuousOn ((cont _).mono (cyl_inside I g into n _))

private theorem cyl_nonempty (I : Set ℝ) (g : Bool → ℝ → ℝ) (hI : I.Nonempty)
    (n : ℕ) (bits : ℕ → Bool) : (cyl I g n bits).Nonempty := by
  induction n generalizing bits with
  | zero => exact hI
  | succ n ih => exact (ih _).image _

private theorem read_branch (I : Set ℝ) (g : Bool → ℝ → ℝ) (L : ℕ)
    (unit : I ⊆ Set.Ico 0 1)
    (into : ∀ c, Set.MapsTo (g c) I I)
    (back : ∀ c z, z ∈ I → decimalTail (g c z) L = z)
    (j : ℕ) (bits : ℕ → Bool) (x : ℝ) (hx : x ∈ cyl I g (j+1) bits) :
    ∃ z ∈ I, decimalTail x (j*L) = g (bits j) z := by
  induction j generalizing bits x with
  | zero =>
    obtain ⟨z,hz,rfl⟩ := hx
    refine ⟨z, hz, ?_⟩
    simpa [decimalTail] using (Int.fract_eq_self.mpr (unit (into (bits 0) hz)))
  | succ j ih =>
    obtain ⟨z,hz,rfl⟩ := hx
    have hzI := cyl_inside I g into (j+1) _ hz
    obtain ⟨v,hv,hp⟩ := ih (fun i => bits (i+1)) z hz
    refine ⟨v,hv,?_⟩
    rw [show (j+1)*L = L + j*L by ring, decimalTail_add, back _ _ hzI]
    exact hp

/-- Two disjoint continuous full inverse returns of the same positive length,
with safe intermediate tails, give an actual irrational avoiding every multiple.
The proof chooses the itinerary diagonally against all rational numbers. -/
theorem irrational_avoider_of_two_inverse_returns (k v M L : ℕ) (hL : 0 < L)
    (I : Set ℝ) (nonempty : I.Nonempty) (compact : IsCompact I)
    (unit : I ⊆ Set.Ico 0 1) (g : Bool → ℝ → ℝ)
    (into : ∀ c, Set.MapsTo (g c) I I)
    (cont : ∀ c, ContinuousOn (g c) I)
    (apart : ∀ a ∈ I, ∀ b ∈ I, g false a ≠ g true b)
    (back : ∀ c z, z ∈ I → decimalTail (g c z) L = z)
    (safe : ∀ c z, z ∈ I → Irrational (g c z) → ∀ r < L, missesWord k v M (decimalTail (g c z) r)) :
    ∃ x ∈ I, Irrational x ∧ ∀ m : ℕ, 1 ≤ m → m ≤ M →
      ∀ n, radixBlock 10 n k ((m : ℝ)*x) ≠ (v : ℤ) := by
  classical
  let zeroBranch (q : ℚ) (j : ℕ) := ∃ z ∈ I, decimalTail (q : ℝ) (j*L) = g false z
  let bits (j : ℕ) : Bool := if zeroBranch ((Encodable.decode (α := ℚ) j).getD 0) j then true else false
  obtain ⟨x,hx⟩ := IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
    (fun n => cyl I g n bits) (fun n => cyl_nested I g into n bits)
    (fun n => cyl_nonempty I g nonempty n bits) compact
    (fun n => (cyl_compact I g compact into cont n bits).isClosed)
  have hall := Set.mem_iInter.mp hx
  have steps (j : ℕ) := read_branch I g L unit into back j bits x (hall (j+1))
  have hxirr : Irrational x := by
    rintro ⟨q,rfl⟩
    let j := Encodable.encode q
    have hj : bits j = (if zeroBranch q j then true else false) := by simp [bits, j]
    obtain ⟨a,ha,hb⟩ := steps j
    rw [hj] at hb
    by_cases hz : zeroBranch q j
    · rw [if_pos hz] at hb
      obtain ⟨a',ha',ha0⟩ := hz
      exact apart a' ha' a ha (ha0.symm.trans hb)
    · rw [if_neg hz] at hb
      exact hz ⟨a,ha,hb⟩
  refine ⟨x, hall 0, hxirr, ?_⟩
  intro m hm hM n hw
  let i : Fin M := ⟨m-1, by omega⟩
  have him : i.val+1 = m := by dsimp [i]; omega
  obtain ⟨z,hz,hb⟩ := steps (n/L)
  have hbranch : Irrational (g (bits (n/L)) z) := hb ▸ decimalTail_irrational hxirr _
  have hs := safe (bits (n/L)) z hz hbranch (n%L) (Nat.mod_lt _ hL) i
  rw [← hb, ← decimalTail_add, Nat.div_add_mod'] at hs
  rw [him] at hs
  apply hs
  have hbridge := radixBlock_mul_eq_iff_tail 10 n k (by decide) (m : ℤ) (v : ℤ) x
  simpa [decimalTail] using hbridge.mp (by simpa using hw)

/-- Two full returns may have different lengths. The words uv and vu have the
same length and still start in disjoint branches. -/
theorem irrational_avoider_of_two_return_lengths (k v M : ℕ) (len : Bool → ℕ)
    (hL : ∀ c, 0 < len c)
    (I : Set ℝ) (nonempty : I.Nonempty) (compact : IsCompact I)
    (unit : I ⊆ Set.Ico 0 1) (g : Bool → ℝ → ℝ)
    (into : ∀ c, Set.MapsTo (g c) I I)
    (cont : ∀ c, ContinuousOn (g c) I)
    (apart : ∀ a ∈ I, ∀ b ∈ I, g false a ≠ g true b)
    (back : ∀ c z, z ∈ I → decimalTail (g c z) (len c) = z)
    (safe : ∀ c z, z ∈ I → Irrational (g c z) →
      ∀ r < len c, missesWord k v M (decimalTail (g c z) r)) :
    ∃ x ∈ I, Irrational x ∧ ∀ m : ℕ, 1 ≤ m → m ≤ M →
      ∀ n, radixBlock 10 n k ((m : ℝ)*x) ≠ (v : ℤ) := by
  let L := len false + len true
  let G := fun (c : Bool) (z : ℝ) => g c (g (!c) z)
  have lengths (c : Bool) : L = len c + len (!c) := by
    cases c <;> simp [L, Nat.add_comm]
  apply irrational_avoider_of_two_inverse_returns k v M L
    (by dsimp [L]; have := hL false; omega) I nonempty compact unit G
  · exact fun c z hz => into c (into (!c) hz)
  · exact fun c => (cont c).comp (cont (!c)) (into (!c))
  · intro a ha b hb
    exact apart _ (into true ha) _ (into false hb)
  · intro c z hz
    dsimp [G]
    rw [lengths c, decimalTail_add, back _ _ (into (!c) hz), back _ _ hz]
  · intro c z hz hi r hr
    by_cases hr' : r < len c
    · exact safe c _ (into (!c) hz) hi r hr'
    · have late : r - len c < len (!c) := by rw [lengths c] at hr; omega
      have he : r = len c + (r-len c) := by omega
      have irr : Irrational (g (!c) z) := by
        rw [← back c _ (into (!c) hz)]
        exact decimalTail_irrational hi _
      change missesWord k v M (decimalTail (g c (g (!c) z)) r)
      rw [he, decimalTail_add, back c _ (into (!c) hz)]
      exact safe (!c) z hz irr (r-len c) late

/-- Prepended equal-length decimal words provide the two full inverse branches.
Only the avoidance of intermediate positions in the displayed interval remains
to be checked. The strict upper bound excludes the all-nines fixed point. -/
theorem irrational_avoider_of_two_decimal_words (k v M L a c : ℕ)
    (hL : 0 < L) (hac : a < c) (hc : c + 1 < 10^L)
    (safe : ∀ d : ℕ, d = a ∨ d = c → ∀ z : ℝ,
      z ∈ Set.Icc ((a : ℝ)/((10 : ℝ)^L-1)) ((c : ℝ)/((10 : ℝ)^L-1)) →
      Irrational z → ∀ r < L,
        missesWord k v M (decimalTail (((d : ℝ)+z)/(10 : ℝ)^L) r)) :
    ∃ x : ℝ, 0 ≤ x ∧ x < 1 ∧ Irrational x ∧ ∀ m : ℕ, 1 ≤ m → m ≤ M →
      ∀ n, radixBlock 10 n k ((m : ℝ)*x) ≠ (v : ℤ) := by
  let B := (10 : ℝ)^L
  let u := (a : ℝ)/(B-1)
  let w := (c : ℝ)/(B-1)
  let I := Set.Icc u w
  let val (b : Bool) : ℕ := if b then c else a
  let g (b : Bool) (z : ℝ) := ((val b : ℝ)+z)/B
  have hB1 : 1 < B := one_lt_pow₀ (by norm_num) (by omega)
  have hB : 0 < B := by linarith
  have hp : 0 < B-1 := by linarith
  have hc' : (c : ℝ)+1 < B := by dsimp [B]; exact_mod_cast hc
  have hac' : (a : ℝ)+1 ≤ c := by exact_mod_cast (show a+1 ≤ c by omega)
  have hu0 : 0 ≤ u := div_nonneg (Nat.cast_nonneg _) hp.le
  have hw1 : w < 1 := (div_lt_iff₀ hp).2 (by linarith)
  have huw : u ≤ w := div_le_div_of_nonneg_right (by exact_mod_cast hac.le) hp.le
  have unit : I ⊆ Set.Ico 0 1 := fun z hz => ⟨hu0.trans hz.1, lt_of_le_of_lt hz.2 hw1⟩
  have eqU : (a : ℝ) + u = u*B := by
    have h : u * (B-1) = (a : ℝ) := div_mul_cancel₀ _ hp.ne'
    linarith only [h]
  have eqW : (c : ℝ) + w = w*B := by
    have h : w * (B-1) = (c : ℝ) := div_mul_cancel₀ _ hp.ne'
    linarith only [h]
  have ineq (b : Bool) : (a : ℝ) ≤ val b ∧ (val b : ℝ) ≤ c := by
    cases b <;> simp [val, hac.le]
  have into (b : Bool) : Set.MapsTo (g b) I I := by
    intro z hz
    exact ⟨(le_div_iff₀ hB).2 (by linarith only [eqU, hz.1, (ineq b).1]),
      (div_le_iff₀ hB).2 (by linarith only [eqW, hz.2, (ineq b).2])⟩
  have back (b : Bool) (z : ℝ) (hz : z ∈ I) : decimalTail (g b z) L = z := by
    change Int.fract (B * (((val b : ℝ) + z)/B)) = z
    have he : B * (((val b : ℝ) + z)/B) = z + val b := by field_simp; ring
    rw [he, Int.fract_add_natCast, Int.fract_eq_self.mpr (unit hz)]
  obtain ⟨x,hx,hirr,avoids⟩ := irrational_avoider_of_two_inverse_returns k v M L hL
    I ⟨u, le_rfl, huw⟩ isCompact_Icc unit g into
    (fun b => ((continuous_const.add continuous_id).div_const B).continuousOn)
    (by
      intro z hz z' hz'
      change ((a : ℝ)+z)/B ≠ ((c : ℝ)+z')/B
      apply ne_of_lt
      apply (div_lt_div_iff_of_pos_right hB).2
      linarith only [(unit hz).2, (unit hz').1, hac'])
    back (by
      intro b z hz hirr r hr
      have hzirr : Irrational z := back b z hz ▸ decimalTail_irrational hirr L
      apply safe (val b) (by cases b <;> simp [val]) z hz hzirr r hr)
  exact ⟨x, (unit hx).1, (unit hx).2, hirr, avoids⟩

end DecimalBlocks
