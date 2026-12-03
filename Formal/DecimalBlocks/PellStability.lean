import Mathlib.Tactic
import Mathlib.Data.Real.Irrational

namespace DecimalBlocks.PellStability

/-- For a negative Pell solution the interval from t*p/q to t*sqrt(2)
contains no integer whenever 0<t<q. -/
theorem no_grid_crossing {p q t : ℤ} (hp : 0≤p) (ht : 0<t) (tq : t<q)
    (pell : p^2+1=2*q^2) (b : ℤ) :
    ¬ ((t:ℝ)*p/q ≤ b ∧ (b:ℝ) ≤ t*Real.sqrt 2) := by
  rintro ⟨left,right⟩
  have tr : (0:ℝ)<t := by exact_mod_cast ht
  have pr : (0:ℝ)≤p := by exact_mod_cast hp
  have qr : (0:ℝ)<q := by exact_mod_cast ht.trans tq
  have br : (0:ℝ)≤b := (by positivity : (0:ℝ)≤t*p/q).trans left
  have strict : (b:ℝ)<t*Real.sqrt 2 :=
    lt_of_le_of_ne right ((irrational_sqrt_two.intCast_mul ht.ne').ne_int b).symm
  have bound := pow_lt_pow_left₀ strict br (by decide : 2 ≠ 0)
  rw [mul_pow,Real.sq_sqrt (by norm_num),mul_comm ((t:ℝ)^2)] at bound
  have discrete : b^2+1 ≤ 2*t^2 := by
    have : b^2 < 2*t^2 := by exact_mod_cast bound
    omega
  have discR : (b:ℝ)^2+1 ≤ 2*(t:ℝ)^2 := by exact_mod_cast discrete
  have delta := mul_le_mul_of_nonneg_right discR (sq_nonneg (q:ℝ))
  have sqLeft := pow_le_pow_left₀ (mul_nonneg tr.le pr) ((div_le_iff₀ qr).mp left) 2
  have gap := pow_lt_pow_left₀ (show (t:ℝ)<q by exact_mod_cast tq) tr.le (by decide : 2 ≠ 0)
  have pellR : (p:ℝ)^2+1=2*(q:ℝ)^2 := by exact_mod_cast pell
  nlinarith only [sqLeft,delta,gap,congrArg (fun x : ℝ => (t:ℝ)^2*x) pellR]

private theorem band {n a m r : ℤ} (hn : 0<n) (x : ℝ) :
    |(a:ℝ)*x-m| < r/n ↔
      ((m*n-r:ℤ):ℝ) < ((n*a:ℤ):ℝ)*x ∧ ((n*a:ℤ):ℝ)*x < ((m*n+r:ℤ):ℝ) := by
  have nr : (0:ℝ)<n := by exact_mod_cast hn
  rw [abs_lt,←neg_div,div_lt_iff₀ nr,lt_div_iff₀ nr]
  push_cast
  constructor <;> rintro ⟨l,u⟩ <;> constructor <;> linarith

/-- Simultaneous exact stability at *all* integer bins on the grid 1/n. -/
theorem pell_band_iff (p q a n m r : ℤ) (hp : 0≤p) (hn : 0<n) (ha : 0<a)
    (scale : n*a<q) (pell : p^2+1=2*q^2) :
    |(a:ℝ)*(p/q)-m| < r/n ↔ |(a:ℝ)*Real.sqrt 2-m| < r/n := by
  have ht := mul_pos hn ha
  have qr : (0:ℝ)<q := by exact_mod_cast ht.trans scale
  have pr : (0:ℝ)≤p := by exact_mod_cast hp
  have tr : (0:ℝ)≤(n*a:ℤ) := by exact_mod_cast ht.le
  have pellR : (p:ℝ)^2+1=2*(q:ℝ)^2 := by exact_mod_cast pell
  have prt : (p:ℝ) /q ≤ Real.sqrt 2 := by
    apply (div_le_iff₀ qr).mpr
    have sq : (Real.sqrt 2*(q:ℝ))^2=2*(q:ℝ)^2 := by
      rw [mul_pow,Real.sq_sqrt (by norm_num)]
    have nn := mul_nonneg (Real.sqrt_nonneg 2) qr.le
    nlinarith
  have order := mul_le_mul_of_nonneg_left prt tr
  have avoid (b : ℤ) := no_grid_crossing hp ht scale pell b
  simp only [mul_div_assoc] at avoid
  rw [band hn,band hn]
  constructor
  · rintro ⟨l,u⟩
    refine ⟨l.trans_le order,?_⟩
    exact lt_of_not_ge fun bigger => avoid (m*n+r) ⟨u.le,bigger⟩
  · rintro ⟨l,u⟩
    exact ⟨lt_of_not_ge (fun smaller => avoid (m*n-r) ⟨smaller,l.le⟩),order.trans_lt u⟩

/-- Signed differences (including zero) give the same small-distance
predicate for sqrt(2) and its negative Pell approximant. -/
theorem pell_integer_hit_iff (p q a n r : ℤ) (hp : 0≤p) (hn : 0<n)
    (scale : n*|a|<q) (pell : p^2+1=2*q^2) :
    (∃ m : ℤ, |(a:ℝ)*(p/q)-m| < r/n) ↔
    ∃ m : ℤ, |(a:ℝ)*Real.sqrt 2-m| < r/n := by
  rcases lt_trichotomy 0 a with pos | rfl | neg
  · rw [abs_of_pos pos] at scale
    exact exists_congr fun m => pell_band_iff p q a n m r hp hn pos scale pell
  · simp
  · rw [abs_of_neg neg] at scale
    apply exists_congr
    intro m
    have eq := pell_band_iff p q (-a) n (-m) r hp hn (neg_pos.mpr neg) scale pell
    push_cast at eq
    simpa only [neg_mul,neg_sub_neg,abs_sub_comm (m:ℝ)] using eq

end DecimalBlocks.PellStability
