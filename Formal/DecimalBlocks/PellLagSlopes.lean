import DecimalBlocks.PellLagCounts
import Mathlib.Tactic

namespace DecimalBlocks.PellLagSlopes

open PellLagCounts

/-- Consecutive circle hits use one integer numerator, scaled at each step. -/
theorem run_deep {u r : ℝ} {n : ℕ} (small : 11*r ≤ 1)
    (hit : ∀ j ≤ n, Near (10^j*u) r) :
    ∃ p : ℤ, |u-p| < r / 10^n := by
  obtain ⟨p,hp⟩ := hit 0 (Nat.zero_le _)
  simp only [pow_zero, one_mul] at hp
  have track (j : ℕ) (hj : j ≤ n) : |(10:ℝ)^j*(u-p)| < r := by
    induction j with
    | zero => simpa using hp
    | succ j ih =>
      have prev := ih (by omega)
      obtain ⟨q,hq⟩ := hit (j+1) hj
      have bounds := abs_lt.mp prev
      have next := abs_lt.mp hq
      have signed : |(10:ℝ)^(j+1)*p - q| < 1 := by
        rw [abs_lt, pow_succ] at *
        constructor <;> nlinarith only [bounds.1,bounds.2,next.1,next.2,small]
      have sz : |(10:ℤ)^(j+1)*p-q| < 1 := by exact_mod_cast signed
      have z : (10:ℤ)^(j+1)*p=q := by
        rw [abs_lt] at sz
        omega
      have zr : (10:ℝ)^(j+1)*p=q := by exact_mod_cast z
      rwa [mul_sub,zr]
  refine ⟨p,(lt_div_iff₀ (by positivity : 0<(10:ℝ)^n)).mpr ?_⟩
  have h := track n le_rfl
  simpa [abs_mul, abs_of_pos (by positivity : 0<(10:ℝ)^n), mul_comm] using h

/-- At a hit run's left endpoint, the selected numerator has no factor ten. -/
theorem ten_not_dvd_at_start {u r : ℝ} {p : ℤ}
    (before : ¬ Near u r) (hit : |10*u-p|<r) : ¬ (10:ℤ) ∣ p := by
  rintro ⟨v,rfl⟩
  apply before
  refine ⟨v, ?_⟩
  push_cast at hit
  rw [←mul_sub, abs_mul] at hit
  norm_num at hit
  linarith [abs_nonneg (u-(v:ℝ))]

/-- Different decimal starting times cannot produce the same rational slope
when the two integer numerators are both canonical. -/
theorem slope_time_unique {i j d e : ℕ} {p q : ℤ}
    (hd : 0<d) (he : 0<e) (hp : ¬(10:ℤ) ∣ p) (hq : ¬(10:ℤ) ∣ q)
    (same : p * ((10:ℤ)^j*(10^e-1)) = q * (10^i*(10^d-1))) : i=j := by
  have one_side {a b d' e' : ℕ} {p' q' : ℤ} (ab : a<b) (dd : 0<d')
      (eq : p' * ((10:ℤ)^b*(10^e'-1)) = q' * (10^a*(10^d'-1))) :
      (10:ℤ) ∣ q' := by
    obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le (Nat.succ_le_of_lt ab)
    obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le dd
    have vb : b = a+(v+1) := by omega
    have wd : d' = w+1 := by omega
    rw [vb,pow_add,wd] at eq
    have cancel : (10:ℤ)^a * (p'*(10^(v+1)*(10^e'-1))) =
        10^a * (q'*(10^(w+1)-1)) := by linear_combination eq
    have ident := mul_left_cancel₀ (by positivity : (10:ℤ)^a ≠ 0) cancel
    refine ⟨q' * 10^w - p' * 10^v * (10^e'-1), ?_⟩
    simp only [pow_succ] at ident
    linear_combination ident
  rcases lt_trichotomy i j with h|h|h
  · exact False.elim (hq (one_side h hd same))
  · exact h
  · exact False.elim (hp (one_side h he same.symm))

/-- A determinant comparison with distinct errors. The coefficients can
first be divided by the common initial power of ten. -/
theorem weighted_determinant {A B : ℕ} {p q : ℤ} {u r s : ℝ}
    (ha : 0<A) (hb : 0<B)
    (hp : |(A:ℝ)*u-p|<r) (hq : |(B:ℝ)*u-q|<s)
    (width : (B:ℝ)*r+A*s ≤ 1) : (B:ℤ)*p=A*q := by
  rw [abs_lt] at hp hq
  have ar : (0:ℝ)<A := by exact_mod_cast ha
  have br : (0:ℝ)<B := by exact_mod_cast hb
  have p₁ := mul_lt_mul_of_pos_left hp.1 br
  have p₂ := mul_lt_mul_of_pos_left hp.2 br
  have q₁ := mul_lt_mul_of_pos_left hq.1 ar
  have q₂ := mul_lt_mul_of_pos_left hq.2 ar
  have hi : (B:ℝ)*p-A*q<1 := by linarith only [p₁,q₂,width]
  have lo : (-1:ℝ)<B*p-A*q := by linarith only [p₂,q₁,width]
  have hi' : (B:ℤ)*p-A*q<1 := by exact_mod_cast hi
  have lo' : (-1:ℤ)<B*p-A*q := by exact_mod_cast lo
  omega

private theorem power_budget {c n u : ℕ} (hc : c ≤ 10^u) (depth : u+1 ≤ n) :
    (c:ℝ)*(1/(10:ℝ)^n) ≤ 1/10 := by
  have hn : c*10 ≤ 10^n := calc
    _ ≤ 10^u*10 := Nat.mul_le_mul_right _ hc
    _ = 10^(u+1) := (pow_succ 10 u).symm
    _ ≤ 10^n := Nat.pow_le_pow_right (by decide) depth
  rw [mul_one_div,div_le_div_iff₀ (by positivity) (by norm_num),one_mul]
  exact_mod_cast hn

/-- Two long-run witnesses separated by h>0 time steps force a gap:
if the later run is already deeper than d, the earlier run cannot
extend more than e places past the later start. -/
theorem later_start_gap {d e h a b : ℕ} {p q : ℤ} {u : ℝ}
    (hd : 0<d) (he : 0<e) (hh : 0<h) (lateDeep : d+1 ≤ b)
    (canonical : ¬(10:ℤ) ∣ q)
    (first : |((10^d-1:ℕ):ℝ)*u-p| < 1/(10:ℝ)^a)
    (second : |((10^h*(10^e-1):ℕ):ℝ)*u-q| < 1/(10:ℝ)^b) : a ≤ h+e := by
  by_contra! bad
  have positive (n : ℕ) (hn : 0<n) : 0<10^n-1 :=
    Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' (by decide))
  have budget₁ := power_budget
    (calc 10^h*(10^e-1) ≤ 10^h*10^e := Nat.mul_le_mul_left _ (Nat.sub_le ..)
          _ = 10^(h+e) := (pow_add ..).symm) bad
  have budget₂ := power_budget (c:=10^d-1) (u:=d) (Nat.sub_le ..) lateDeep
  have det := weighted_determinant (positive d hd) (Nat.mul_pos (by positivity) (positive e he))
    first second (by linarith only [budget₁,budget₂])
  have ed : 1≤10^e := Nat.one_le_pow _ _ (by decide)
  have dd : 1≤10^d := Nat.one_le_pow _ _ (by decide)
  push_cast [ed,dd] at det
  obtain ⟨v,hv⟩ := Nat.exists_eq_add_of_le hh
  obtain ⟨w,hw⟩ := Nat.exists_eq_add_of_le hd
  have heq : h=v+1 := by omega
  have deq : d=w+1 := by omega
  apply canonical
  refine ⟨10^w*q-10^v*(10^e-1)*p, ?_⟩
  rw [heq,deq,pow_succ,pow_succ] at det
  linear_combination det

/-- Integer repetition factor for a primitive phase of period g. -/
def copies (g : ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => 10^(g*n) + copies g n

theorem copies_factor (g m : ℕ) :
    ((10:ℤ)^g-1)*(copies g m : ℤ)=(10:ℤ)^(g*m)-1 := by
  induction m with
  | zero => simp [copies]
  | succ m ih =>
    simp only [copies, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat]
    rw [Nat.mul_succ,pow_add]
    linear_combination ih

/-- The error for a repeated rational label scales by its exact
integer repetition factor, with no decimal approximation. -/
theorem copied_error (u : ℝ) (p : ℤ) (g m : ℕ) :
    ((10:ℝ)^(g*m)-1)*u-(copies g m : ℝ)*p =
    (copies g m : ℝ)*(((10:ℝ)^g-1)*u-p) := by
  have f : ((10:ℝ)^g-1)*(copies g m : ℝ)=(10:ℝ)^(g*m)-1 := by
    exact_mod_cast copies_factor g m
  rw [←f]
  ring

/-- A hit coming from r+1 copies of the primitive label forces all
the primitive hits up to the difference of the two lags. -/
theorem copied_hit_forces_run {u r : ℝ} {p : ℤ} {g m : ℕ}
    (hit : |((10:ℝ)^(g*(m+1))-1)*u-(copies g (m+1) : ℝ)*p| < r)
    (t : ℕ) (ht : t ≤ g*m) : Near ((10:ℝ)^t*((10^g-1)*u)) r := by
  rw [copied_error,abs_mul,abs_of_nonneg (Nat.cast_nonneg _)] at hit
  refine ⟨(10:ℤ)^t*p, ?_⟩
  have bound : 10^t ≤ copies g (m+1) :=
    (Nat.pow_le_pow_right (by decide) ht).trans (Nat.le_add_right ..)
  have rb : (10:ℝ)^t ≤ copies g (m+1) := by exact_mod_cast bound
  push_cast
  rw [←mul_sub,abs_mul,abs_of_pos (by positivity : 0<(10:ℝ)^t)]
  exact (mul_le_mul_of_nonneg_right rb (abs_nonneg _)).trans_lt hit

private theorem either_floor_of_le {u v : ℝ} (ord : u≤v) (small : v-u<1/9) :
    ⌊u⌋=⌊v⌋ ∨ ⌊u+1/9⌋=⌊v+1/9⌋ := by
  by_cases eq : ⌊u⌋=⌊v⌋
  · exact Or.inl eq
  right
  have lower : ⌊u⌋<⌊v⌋ := lt_of_le_of_ne (Int.floor_mono ord) eq
  have left : u<(⌊v⌋:ℤ) := by
    have z : (⌊u⌋:ℝ)+1≤(⌊v⌋:ℤ) := by exact_mod_cast (show ⌊u⌋+1≤⌊v⌋ by omega)
    exact (Int.lt_floor_add_one _).trans_le z
  have right := Int.floor_le v
  have fu : ⌊u+1/9⌋=⌊v⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  have fv : ⌊v+1/9⌋=⌊v⌋ := Int.floor_eq_iff.mpr ⟨by linarith,by linarith⟩
  exact fu.trans fv.symm

private theorem ninth_fixed (n : ℕ) : ∃ z : ℤ, (10:ℝ)^n/9=(z:ℝ)+1/9 := by
  induction n with
  | zero => exact ⟨0,by norm_num⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨10*z+1, ?_⟩
    push_cast
    rw [pow_succ]
    linarith

/-- Two fixed decimal-grid shifts suffice to read the same word
whenever the scaled endpoints are separated by less than 1/9. -/
theorem two_decimal_grids (u v : ℝ) (n : ℕ)
    (near : |(10:ℝ)^n*(u-v)|<1/9) :
    ⌊(10:ℝ)^n*u⌋=⌊(10:ℝ)^n*v⌋ ∨
    ⌊(10:ℝ)^n*(u+1/9)⌋=⌊(10:ℝ)^n*(v+1/9)⌋ := by
  let U := (10:ℝ)^n*u
  let V := (10:ℝ)^n*v
  have h : |U-V|<1/9 := by simpa only [U,V,mul_sub] using near
  have grid : ⌊U⌋=⌊V⌋ ∨ ⌊U+1/9⌋=⌊V+1/9⌋ := by
    rcases le_total U V with hUV | hVU
    · have hb := (abs_lt.mp h).1
      exact either_floor_of_le hUV (by linarith)
    · rcases either_floor_of_le hVU (abs_lt.mp h).2 with h₁ | h₂
      · exact Or.inl h₁.symm
      · exact Or.inr h₂.symm
  rcases grid with hg | hg
  · exact Or.inl hg
  right
  obtain ⟨z,fixed⟩ := ninth_fixed n
  have shift (w : ℝ) : (10:ℝ)^n*(w+1/9)=((10:ℝ)^n*w+1/9)+(z:ℝ) := by
    rw [mul_add,mul_one_div,fixed]
    ring
  rwa [shift,shift,Int.floor_add_intCast,Int.floor_add_intCast,add_left_inj]

/-- When long canonical runs have disjoint initial portions, their
combined original lengths cost at most twice the observed prefix. -/
theorem packed_run_sum (S : Finset ℕ) (len : ℕ → ℕ) (D N : ℕ)
    (long : ∀ i ∈ S, 4*D ≤ len i)
    (ends : ∀ i ∈ S, i+len i ≤ N)
    (gap : ∀ i ∈ S, ∀ j ∈ S, i<j → i+(len i-2*D)≤j) :
    ∑ i ∈ S, len i ≤ 2*N := by
  classical
  let intervals := S.sigma (fun i => Finset.range (len i-2*D))
  let f (p : Σ _ : ℕ, ℕ) := p.1+p.2
  have within (p : Σ _ : ℕ, ℕ) (hp : p∈intervals) : f p ∈ Finset.range N := by
    obtain ⟨hi,hr⟩ := Finset.mem_sigma.mp hp
    have ht := Finset.mem_range.mp hr
    have endi := ends _ hi
    apply Finset.mem_range.mpr
    dsimp [f]
    omega
  have inj : Set.InjOn f (intervals : Set (Σ _ : ℕ, ℕ)) := by
    rintro ⟨i,a⟩ hi ⟨j,b⟩ hj heq
    obtain ⟨iS,ar⟩ := Finset.mem_sigma.mp hi
    obtain ⟨jS,br⟩ := Finset.mem_sigma.mp hj
    have aa := Finset.mem_range.mp ar
    have bb := Finset.mem_range.mp br
    change i+a = j+b at heq
    change a < len i-2*D at aa
    change b < len j-2*D at bb
    rcases lt_trichotomy i j with h|h|h
    · have := gap i iS j jS h
      omega
    · subst j
      congr 1; omega
    · have := gap j jS i iS h
      omega
  have bound := Finset.card_le_card_of_injOn f within inj
  change intervals.card ≤ (Finset.range N).card at bound
  simp only [intervals,Finset.card_sigma,Finset.card_range] at bound
  calc
    ∑ i ∈ S, len i ≤ ∑ i ∈ S, 2*(len i-2*D) := by
      apply Finset.sum_le_sum
      intro i hi
      have h := long i hi
      omega
    _ = 2*(∑ i ∈ S, (len i-2*D)) := by rw [Finset.mul_sum]
    _ ≤ 2*N := Nat.mul_le_mul_left _ bound

end DecimalBlocks.PellLagSlopes
