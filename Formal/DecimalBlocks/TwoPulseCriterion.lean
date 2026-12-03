import DecimalBlocks.SparseCopies
import DecimalBlocks.DoubledExceptions

namespace DecimalBlocks.TwoMarkers
open Finset Filter
noncomputable section

/-- The marked digit occurs arbitrarily late with arbitrarily long zero runs
on both sides; no restriction is imposed on the rest of the stream. -/
def HasIsolatedMarker (x : ℝ) (d : ℕ) : Prop :=
  ∀ (N k : ℕ), ∃ p ≥ N+k, decimalDigit x p=d ∧
    (∀ i : ℕ, p ≤ i+k → i < p → decimalDigit x i=0) ∧
    (∀ i : ℕ, p < i → i ≤ p+k → decimalDigit x i=0)

theorem isolated_marker_reads (x : ℝ) (hx : 0≤x) (d m : ℕ) (marker : HasIsolatedMarker x d)
    (bad : ∀ᶠ n : ℕ in atTop, decimalDigit ((m:ℝ)*x) n ≠ 7) (j : ℕ) :
    (m*d)/10^j%10 ≠ 7 := by
  obtain ⟨k,hm⟩ := pow_unbounded_of_one_lt m (by decide : (1:ℕ)<10)
  obtain ⟨N,cut⟩ := eventually_atTop.mp bad
  obtain ⟨p,hp,hit,left,right⟩ := marker N (j+k)
  let n := p-j
  have eq : n+j=p := by dsimp [n]; omega
  have h := SparseCopies.copy_at_digit x hx m n j k d hm
    (fun i lo hi => left i (by omega) (by omega)) (eq.symm ▸ hit)
    (fun i lo hi => right i (by omega) (by omega))
  exact h ▸ cut n (by dsimp [n]; omega)

def scaled (r m : ℕ) : ℝ := (m:ℝ)/(10:ℝ)^r

theorem scaled_digit (r m j : ℕ) (hj : j<r) :
    decimalDigit (scaled r m) j = m/10^(r-(j+1))%10 := by
  have pr : (10:ℝ)^r=(10:ℝ)^(j+1)*10^(r-(j+1)) := by
    rw [←pow_add]; congr 1; omega
  have form : (10:ℝ)^(j+1)*scaled r m=(m:ℝ)/((10^(r-(j+1)):ℕ):ℝ) := by
    dsimp [scaled]; push_cast; rw [pr]; field_simp; ring
  change ⌊(10:ℝ)^(j+1)*scaled r m⌋₊%10=_
  rw [form,Nat.floor_div_natCast,Nat.floor_natCast]

/-- Zero-padded low decimal digits of an integer, in reading order. -/
def suffixWord (r m : ℕ) : Fin r → Fin 10 :=
  wordAt (realDigitStream (scaled r m)) r 0

theorem suffixWord_value (r m : ℕ) : wordValue (suffixWord r m) = m%10^r := by
  have hx : 0≤scaled r m := by dsimp [scaled]; positivity
  have h := wordValue_digits _ hx 0 r
  rw [radixBlock_eq_prefix_mod 10 0 r (by decide) _ hx] at h
  change ((wordValue (suffixWord r m) : ℕ):ℤ) = _ at h
  have he : (10:ℝ)^r * scaled r m=m := by dsimp [scaled]; field_simp
  simp only [zero_add,Nat.cast_ofNat,he,Nat.floor_natCast] at h
  exact_mod_cast h

private theorem suffixWord_safe (r m : ℕ)
    (one : ∀ j : ℕ, m/10^j%10 ≠ 7) (two : ∀ j : ℕ, (m*2)/10^j%10 ≠ 7) :
    suffixWord r m ∈ safeWords r := by
  apply mem_safeWords.mpr
  refine ⟨?_,?_⟩
  · intro i h
    have eq := congrArg Fin.val h
    change decimalDigit (scaled r m) (0+i.val)=7 at eq
    rw [Nat.zero_add,scaled_digit _ _ _ i.isLt] at eq
    exact one _ eq
  · intro j hj hd
    change decimalDigit (scaled r m) (0+(j+1))<5
    simp only [Nat.zero_add]
    by_contra! h5
    have d : decimalDigit (scaled r m) j=3 ∨ decimalDigit (scaled r m) j=8 := by
      have h := hd.imp (congrArg Fin.val) (congrArg Fin.val)
      simpa [suffixWord,wordAt,realDigitStream] using h
    have sev := (doubled_seven_iff _ j).mpr ⟨d,h5⟩
    have mul : 2*scaled r m=scaled r (m*2) := by simp [scaled]; ring
    rw [mul,scaled_digit _ _ _ (by omega)] at sev
    exact two _ sev

/-- Under the two isolated-marker hypotheses the complete exceptional set
satisfies the same automaton count, with constant 1 on every multiplier interval. -/
theorem exceptional_two_markers (x : ℝ) (hx : 0≤x)
    (one : HasIsolatedMarker x 1) (two : HasIsolatedMarker x 2)
    (a r : ℕ) (S : Finset ℕ) (short : ∀ i∈S, i<10^r)
    (avoid : ∀ i∈S, ∀ᶠ n : ℕ in atTop, decimalDigit (((a+i:ℕ):ℝ)*x) n ≠ 7) :
    S.card ≤ (safeWords r).card := by
  apply card_le_card_of_injOn (fun i => suffixWord r (a+i))
  · intro i hi
    exact suffixWord_safe _ _ (by simpa using isolated_marker_reads x hx 1 _ one (avoid i hi))
      (isolated_marker_reads x hx 2 _ two (avoid i hi))
  · intro i hi j hj eq
    have congruence : (a+i) ≡ (a+j) [MOD 10^r] := by
      change (a+i)%10^r=(a+j)%10^r
      simpa only [suffixWord_value] using congrArg wordValue eq
    exact (congruence.add_left_cancel' a).eq_of_lt_of_lt (short i hi) (short j hj)

end
end DecimalBlocks.TwoMarkers
