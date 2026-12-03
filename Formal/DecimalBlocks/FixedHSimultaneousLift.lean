import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic

namespace DecimalBlocks.FixedHSimultaneousLift

def unit : Zsqrtd 2 := ⟨19601, 13860⟩

theorem unit_residues (j : ℕ) :
    (unit^j).re % 10 = 1 ∧ (unit^j).im % 10 = 0 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Zsqrtd.mul_re, Zsqrtd.mul_im]
    change (_ * 19601 + 2 * _ * 13860) % 10 = 1 ∧
      (_ * 13860 + _ * 19601) % 10 = 0
    omega

/-- The product in both embeddings, together with the location of the new
coefficient. The scale W is the expanding real embedding of the Pell unit. -/
theorem lift_row {x M N W Q scale a b X η : ℝ}
    (hx : x*x = 2) (norm : (M-N*x)*W=1) (emb : W=M+N*x)
    (nw : 0≤N) (nw' : N≤W) (wp : 0<W) (sc : Q=scale*W)
    (rangeL : 1≤scale ∧ scale≤2) (small : η≤1/10)
    (phase : 1/4 ≤ b-scale*X ∧ b-scale*X ≤ 1/2) (hit : |a-b*x|≤η) :
    0 < N*a+M*b-Q*X ∧ N*a+M*b-Q*X < Q ∧
      |M*a+2*N*b-(N*a+M*b)*x| * Q ≤ 2*η := by
  have row : N*a+M*b-Q*X = W*(b-scale*X)+N*(a-b*x) := by rw [sc,emb]; ring
  have err := abs_le.mp hit
  have ηpos := le_trans (abs_nonneg _) hit
  have a1 := mul_le_mul_of_nonneg_left err.1 nw
  have a2 := mul_le_mul_of_nonneg_left err.2 nw
  have a3 := mul_le_mul_of_nonneg_right nw' ηpos
  have a4 := mul_le_mul_of_nonneg_left small wp.le
  have a5 := mul_le_mul_of_nonneg_left phase.1 wp.le
  have a6 := mul_le_mul_of_nonneg_left phase.2 wp.le
  have qw : W ≤ Q := by rw [sc]; nlinarith [mul_le_mul_of_nonneg_right rangeL.1 wp.le]
  have id : M*a+2*N*b-(N*a+M*b)*x=(M-N*x)*(a-b*x) := by
    linear_combination -(N*b)*hx
  have pos : 0 ≤ M-N*x := by by_contra! h; nlinarith [mul_neg_of_neg_of_pos h wp]
  have scaled : (M-N*x)*Q=scale := by rw [sc]; nlinarith [congrArg (fun y : ℝ => scale*y) norm]
  refine ⟨by rw [row]; linarith, by rw [row]; linarith, ?_⟩
  rw [id,abs_mul,abs_of_nonneg pos]
  calc
    _ = ((M-N*x)*Q)*|a-b*x| := by ring
    _ ≤ 2*η := by rw [scaled]; exact mul_le_mul rangeL.2 hit (abs_nonneg _) (by norm_num)

/-- Because the unit is the identity modulo ten, a seed coefficient in
class 1 gives a new coefficient in that same class. -/
theorem new_last_digit (j t : ℕ) (a b : ℤ) (ht : 0<t) (hb : b % 10 = 1) :
    ((unit^j).im*a+(unit^j).re*b-(10:ℤ)^t) % 10 = 1 := by
  have hp : (10:ℤ)^t % 10 = 0 := Int.emod_eq_zero_of_dvd (dvd_pow_self _ ht.ne')
  have h := unit_residues j
  simp [Int.sub_emod, Int.add_emod, Int.mul_emod, h.1, h.2, hb, hp]

theorem unit_facts (j : ℕ) : 0 < (unit^j).re ∧ 0 ≤ (unit^j).im ∧
    (unit^j).norm = 1 := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [pow_succ, Zsqrtd.mul_re, Zsqrtd.mul_im, Zsqrtd.norm_mul, ih.2.2]
    change 0 < _ * 19601 + 2 * _ * 13860 ∧ 0 ≤ _ * 13860 + _ * 19601 ∧ 1 * unit.norm = 1
    exact ⟨by omega, by omega, by decide⟩

/-- A matched phase produces a positive actual coefficient, its required
last digit, and an integer witnessing the stated approximation to sqrt(2). -/
theorem actual_hit (h j r : ℕ) (a b : ℤ) (scale η : ℝ)
    (hr : 0 < r) (hb : b % 10 = 1)
    (sc : (10:ℝ)^h = scale * ((unit^j).re + (unit^j).im * Real.sqrt 2))
    (rangeScale : 1 ≤ scale ∧ scale ≤ 2) (small : η ≤ 1/10)
    (phase : 1/4 ≤ (b:ℝ)-scale*10^r ∧ (b:ℝ)-scale*10^r ≤ 1/2)
    (hit : |(a:ℝ)-b*Real.sqrt 2| ≤ η) :
    ∃ l p : ℤ, 0 < l ∧ l < (10:ℤ)^h ∧ l % 10 = 1 ∧
      |(p:ℝ)-((10:ℝ)^(h+r)+l)*Real.sqrt 2| * 10^h ≤ 2*η := by
  let M := (unit^j).re
  let N := (unit^j).im
  have ⟨hM,hN,hU⟩ := unit_facts j
  have sq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have sq1 : 1 ≤ Real.sqrt 2 := by nlinarith [Real.sqrt_nonneg 2]
  have nn : (0:ℝ) ≤ N := by exact_mod_cast hN
  have pos : (0:ℝ) < M := by exact_mod_cast hM
  have wn : (N:ℝ) ≤ M+N*Real.sqrt 2 := by nlinarith [mul_le_mul_of_nonneg_left sq1 nn]
  rw [Zsqrtd.norm_def] at hU
  have normZ : M*M-2*N*N=1 := hU
  have normR : (M:ℝ)*M-2*N*N=1 := by exact_mod_cast normZ
  have norm : ((M:ℝ)-N*Real.sqrt 2)*(M+N*Real.sqrt 2)=1 := by
    linear_combination normR - (N:ℝ)^2*sq
  obtain ⟨lo,hi,err⟩ := lift_row sq norm rfl nn wn (by positivity) sc rangeScale small phase hit
  let l := N*a+M*b-(10:ℤ)^(h+r)
  let p := M*a+2*N*b
  have label : (l:ℝ)=(N:ℝ)*a+M*b-10^h*10^r := by simp [l,pow_add]
  refine ⟨l,p,?_,?_,new_last_digit j (h+r) a b (by omega) hb,?_⟩
  · exact_mod_cast (show (0:ℝ)<l by rwa [label])
  · exact_mod_cast (show (l:ℝ)<(10:ℝ)^h by rwa [label])
  · rw [label,pow_add]
    push_cast [p]
    convert err using 2
    ring_nf

/-- If admissible seed coefficients occur in every interval of length G,
the same phase works for all m rows. The last interval in phase space has
width 1 / (4 * D^m); no equidistribution assumption enters this step. -/
theorem nested_phases (D G : ℝ) (good : ℤ → Prop) (hD : 0 < D)
    (room : G ≤ (D-1)/4)
    (supply : ∀ y : ℝ, ∃ b : ℤ, y ≤ b ∧ (b:ℝ) ≤ y+G ∧ good b) (m : ℕ) :
    ∃ L : ℝ, ∀ phase : ℝ, L ≤ phase*D^m → phase*D^m ≤ L+1/4 →
      5/4 ≤ phase ∧ phase ≤ 3/2 ∧
      ∀ i : ℕ, 0 < i → i ≤ m →
        ∃ b : ℤ, good b ∧ 1/4 ≤ (b:ℝ)-phase*D^i ∧ (b:ℝ)-phase*D^i ≤ 1/2 := by
  induction m with
  | zero =>
    refine ⟨5/4, ?_⟩
    intro phase lo hi
    simp only [pow_zero, mul_one] at lo hi
    exact ⟨lo, by linarith, by omega⟩
  | succ m ih =>
    obtain ⟨L, previous⟩ := ih
    obtain ⟨b, lower, upper, hb⟩ := supply (L*D+1/2)
    refine ⟨(b:ℝ)-1/2, ?_⟩
    intro phase lo hi
    have lo' : L*D ≤ (phase*D^m)*D := by
      rw [pow_succ, ← mul_assoc] at lo
      linarith
    have hi' : (phase*D^m)*D ≤ (L+1/4)*D := by
      rw [pow_succ, ← mul_assoc] at hi
      linarith
    obtain ⟨left, right, rows⟩ := previous phase
      (le_of_mul_le_mul_right lo' hD) (le_of_mul_le_mul_right hi' hD)
    refine ⟨left, right, ?_⟩
    intro i ipos imax
    rcases Nat.lt_or_eq_of_le imax with old | rfl
    · exact rows i ipos (by omega)
    · exact ⟨b, hb, by linarith, by linarith⟩

end DecimalBlocks.FixedHSimultaneousLift
