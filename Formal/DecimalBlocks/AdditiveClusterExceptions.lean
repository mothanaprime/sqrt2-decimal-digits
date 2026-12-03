import DecimalBlocks.LinearOrbit
import Mathlib.Tactic

namespace DecimalBlocks.AdditiveClusterExceptions

/-- Legal two-digit prefixes that the indicated third of a turn sends into digit 7. -/
def forbiddenThird (h : ℕ) : Finset ℕ :=
  if h = 1 then {38,39,40,41,42,43,44,45} else {4,5,6,8,9,10,11,12}

theorem third_counts (h : ℕ) (hh : h=1 ∨ h=2) :
    (forbiddenThird h).card=8 ∧
    ∀ t ∈ forbiddenThird h, t<100 ∧ t%10≠7 ∧ t/10≠7 ∧
      210<3*t+100*h ∧ 3*(t+1)+100*h<240 := by
  rcases hh with rfl|rfl <;> decide +kernel

theorem third_forces_seven {h t : ℕ} (hh : h=1 ∨ h=2) (ht : t ∈ forbiddenThird h)
    {x : ℝ} (lo : t/100 ≤ x) (hi : x < (t+1)/100) :
    (7:ℝ)/10 < x+h/3 ∧ x+h/3 < 8/10 := by
  obtain ⟨_,_,_,l,u⟩ := (third_counts h hh).2 t ht
  have lower : (210:ℝ)<3*t+100*h := by exact_mod_cast l
  have upper : 3*((t:ℝ)+1)+100*h<240 := by exact_mod_cast u
  constructor <;> linarith

/-- Adding the recurring third has exactly eight legal input digits
for each possible incoming carry (the output and input both avoid 7). -/
theorem third_carry_count (a c : ℕ) (ha : a=3 ∨ a=6) (hc : c<2) :
    ((Finset.range 10).filter (fun j => j≠7 ∧ (j+a+c)%10≠7)).card=8 := by
  rcases ha with rfl|rfl <;> interval_cases c <;> decide +kernel

/-- Reduced p/q permutes residues using the representatives 0,...,q-1. -/
theorem permutes_grid (p j : ℤ) (q : ℕ) (hq : 0<q) (cop : p.natAbs.Coprime q) :
    ∃ t : ℕ, t<q ∧ ∃ z : ℤ, (t:ℤ)*p=j+(q:ℤ)*z := by
  let a := Int.gcdA p (q:ℤ)
  let b := Int.gcdB p (q:ℤ)
  have g : p.gcd (q:ℤ) = 1 := by simpa [Int.gcd] using cop
  have bez : p*a+(q:ℤ)*b=1 := by
    have h := (Int.gcd_eq_gcd_ab p (q:ℤ)).symm
    rw [g] at h
    exact h
  let u := j*a
  let rem := u%(q:ℤ)
  have qp : 0<(q:ℤ) := by exact_mod_cast hq
  have hr : 0≤rem := Int.emod_nonneg _ (ne_of_gt qp)
  have hl : rem<(q:ℤ) := Int.emod_lt_of_pos _ qp
  have hc : (rem.toNat:ℤ)=rem := Int.toNat_of_nonneg hr
  refine ⟨rem.toNat, by omega,-(u/(q:ℤ)*p+j*b),?_⟩
  have hdiv := Int.emod_add_ediv u (q:ℤ)
  change rem+(q:ℤ)*(u/(q:ℤ))=j*a at hdiv
  rw [hc, show rem=j*a-(q:ℤ)*(u/(q:ℤ)) by linarith only [hdiv]]
  linear_combination j*bez

private theorem offset_interval {a s g err o e sp width : ℝ}
    (gl : a-s+o < g) (gu : g ≤ a-s+o+sp) (ll : -o≤err) (uu : err≤e-o)
    (room : sp+e<width) : a<s+g+err ∧ s+g+err<a+width := by
  constructor <;> linarith

/-- An arbitrary translate of a rational grid perturbed by one-sided errors
of total width q|y-p/q| intersects each open interval longer than that width
plus 1/q.  The integer z selects a lift of the target circle interval. -/
theorem shifted_grid_hits (p : ℤ) (q : ℕ) (hq : 0<q) (cop : p.natAbs.Coprime q)
    (y s a width : ℝ) (room : 1/(q:ℝ)+(q:ℝ)*|y-p/q| < width) :
    ∃ t : ℕ, t<q ∧ ∃ z : ℤ, a < s+t*y-z ∧ s+t*y-z < a+width := by
  have qp : (0:ℝ)<q := by exact_mod_cast hq
  let d := y-p/q
  let offset := if d<0 then (q:ℝ)*|d| else 0
  let left := a-s+offset
  let j : ℤ := ⌊left*q⌋+1
  have jl : left < (j:ℝ)/q := by
    apply (lt_div_iff₀ qp).mpr
    simp [j]
  have ju : (j:ℝ)/q ≤ left+1/q := by
    apply (div_le_iff₀ qp).mpr
    calc (j:ℝ) ≤ left*q+1 := by simpa [j] using add_le_add_right (Int.floor_le (left*q)) 1
         _ = _ := by field_simp
  obtain ⟨t,ht,z,hz⟩ := permutes_grid p j q hq cop
  refine ⟨t,ht,z,?_⟩
  have te : (t:ℝ) ≤ q := by exact_mod_cast ht.le
  have ze : (t:ℝ)*(p/q) = (j:ℝ)/q+z := by
    have ze' : (t:ℝ)*p=(j:ℝ)+(q:ℝ)*z := by exact_mod_cast hz
    field_simp
    linarith only [ze']
  have ye : s+t*y-z = s+(j:ℝ)/q+t*d := by dsimp [d]; linarith only [ze]
  change 1/(q:ℝ)+(q:ℝ)*|d| < width at room
  rw [ye]
  dsimp only [left] at jl ju
  apply offset_interval jl ju _ _ room
  · by_cases hd : d<0
    · simpa only [offset, if_pos hd, abs_of_neg hd, mul_neg, neg_neg] using
        mul_le_mul_of_nonpos_right te hd.le
    · simpa only [offset, if_neg hd, neg_zero] using
        mul_nonneg (Nat.cast_nonneg t) (le_of_not_gt hd)
  · by_cases hd : d<0
    · simpa only [offset, if_pos hd, sub_self] using
        mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg t) hd.le
    · simpa only [offset, if_neg hd, sub_zero, abs_of_nonneg (le_of_not_gt hd)] using
        mul_le_mul_of_nonneg_right te (le_of_not_gt hd)

/-- A single arbitrarily late decimal shift of an irrational step hits every
translated target interval of length 1/(10B), using just 110B points. -/
theorem irrational_shifted_grid {x : ℝ} (hirr : Irrational x)
    (B : ℕ) (hB : 0<B) (N : ℕ) :
    ∃ n ≥ N, ∀ (s a : ℝ), ∃ t : ℕ, t<110*B ∧ ∃ v : ℤ,
      a<s+t*decimalTail x n-v ∧ s+t*decimalTail x n-v<a+1/(10*(B:ℝ)) := by
  have bp : (0:ℝ)<B := by exact_mod_cast hB
  obtain ⟨n,hn,r,lo,hi,err⟩ := decimalTail_linear_approximation (11*B) (by omega) hirr N
  have qp : (0:ℝ)<r.den := by exact_mod_cast r.den_pos
  have den : 11*(B:ℝ)<r.den := by exact_mod_cast lo
  have e : |decimalTail x n-r.num/r.den| ≤ 1/(110*(B:ℝ))/r.den := by
    rw [Rat.cast_def] at err
    push_cast at err
    convert err using 1
    ring
  have ee := (le_div_iff₀ qp).mp e
  have room : 1/(r.den:ℝ)+(r.den:ℝ)*|decimalTail x n-r.num/r.den|<1/(10*(B:ℝ)) := by
    calc
      _ ≤ 1/(r.den:ℝ)+1/(110*(B:ℝ)) := add_le_add_left (by simpa [mul_comm] using ee) _
      _ < 1/(11*(B:ℝ))+1/(110*(B:ℝ)) := by
        have inv := one_div_lt_one_div_of_lt (show 0<11*(B:ℝ) by positivity) den
        linarith only [inv]
      _ = _ := by field_simp; ring
  refine ⟨n,hn,?_⟩
  intro s a
  obtain ⟨t,ht,v,hv⟩ := shifted_grid_hits r.num r.den r.den_pos r.reduced (decimalTail x n)
    s a (1/(10*(B:ℝ))) room
  exact ⟨t,by omega,v,hv⟩

end DecimalBlocks.AdditiveClusterExceptions
