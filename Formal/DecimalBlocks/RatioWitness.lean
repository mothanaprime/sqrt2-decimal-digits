import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Tactic.Ring

namespace DecimalBlocks.RatioWitness

/-- All standard decimal digits of a natural number, padded on the left by zeros. -/
def SevenFree (t : ℕ) : Prop := ∀ j : ℕ, t/10^j%10 ≠ 7

private theorem append_free (n d : ℕ) (hd : d<10) (h7 : d≠7) (hs : SevenFree n) :
    SevenFree (10*n+d) := by
  intro j
  cases j with
  | zero => simpa [Nat.add_mod,Nat.mod_eq_of_lt hd] using h7
  | succ j =>
    rw [pow_succ',←Nat.div_div_eq_div_mul]
    have h : (10*n+d)/10=n := by omega
    simpa [h] using hs j

private theorem zero_free : SevenFree 0 := by simp [SevenFree]

private theorem short_free (t : ℕ) (ht : t<100) (h₀ : t%10≠7) (h₁ : t/10≠7) :
    SevenFree t := by
  have h : SevenFree (t/10) := by
    simpa using append_free 0 (t/10) (by omega) h₁ zero_free
  simpa [Nat.div_add_mod] using append_free (t/10) (t%10) (by omega) h₀ h

private theorem shift_free (t k : ℕ) (h : SevenFree t) : SevenFree (10^k*t) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simpa [pow_succ',Nat.mul_assoc] using append_free (10^k*t) 0 (by decide) (by decide) ih

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem two_digit_certificate : ∀ c : Fin 100, 2≤c.val%10 → ∃ t : Fin 100,
    t.val%10≠7 ∧ t.val/10≠7 ∧ (c.val*t.val%10=7 ∨ (c.val*t.val/10)%10=7) := by
  decide +kernel

private theorem last_two (C : ℕ) (h : 2≤C%10) : ∃ t, SevenFree t ∧ ¬SevenFree (C*t) := by
  obtain ⟨t,low,high,hit⟩ := two_digit_certificate ⟨C%100,by omega⟩ (by dsimp; omega)
  refine ⟨t.val,short_free _ t.isLt low high,?_⟩
  dsimp at hit
  have mod : C*t.val % 100 = C%100*t.val %100 := by
    rw [Nat.mod_mul_mod]
  intro clean
  rcases hit with h | h
  · have := clean 0; simp only [pow_zero,Nat.div_one] at this; omega
  · have := clean 1; simp only [pow_one] at this; omega

private theorem last_one (C : ℕ) (hne : 1<C) (hc : C%10=1) :
    ∃ t, SevenFree t ∧ ¬SevenFree (C*t) := by
  obtain ⟨e,u,undiv,repr⟩ := Nat.exists_eq_pow_mul_and_not_dvd (show C-1≠0 by omega) 10 (by decide)
  have um : u%10≠0 := fun h => undiv (Nat.dvd_of_mod_eq_zero h)
  cases e with
  | zero => simp only [pow_zero,one_mul] at repr; omega
  | succ k =>
    let b := (17-u%10)%10
    have b10 : b<10 := by dsimp [b]; omega
    have b7 : b≠7 := by dsimp [b]; omega
    have s : (u+b)%10=7 := by dsimp [b]; omega
    have bf : SevenFree b := by simpa using append_free 0 b b10 b7 zero_free
    let p := 10^(k+1)
    have pt : p=10*10^k := pow_succ' _ _
    have pg : 1<p := by
      rw [pt]
      have : 0<10^k := by positivity
      omega
    have repr' : C = 1 + p*u := by change C=1+10^(k+1)*u; omega
    refine ⟨p*b+1,?_,?_⟩
    · simpa [pt,Nat.mul_assoc] using append_free (10^k*b) 1 (by decide) (by decide) (shift_free _ _ bf)
    · have form : C*(p*b+1)=p*(p*(u*b)+(u+b))+1 := by rw [repr']; ring
      intro clean
      have avoid := clean (k+1)
      change C*(p*b+1)/p%10≠7 at avoid
      rw [form,Nat.mul_add_div (by omega),Nat.div_eq_of_lt pg,Nat.add_zero] at avoid
      have mul10 : p*(u*b)=10*(10^k*(u*b)) := by rw [pt,Nat.mul_assoc]
      rw [mul10] at avoid
      omega

/-- Each non-shift multiplier ratio admits a seven-free integer whose
product has a seven. Decimal shifts are treated by shifting the offending digit. -/
theorem exists_witness (c : ℕ) (hc : 0<c) (nonshift : ∀ a : ℕ, c≠10^a) :
    ∃ t, SevenFree t ∧ ¬SevenFree (c*t) := by
  obtain ⟨a,C,nd,eq⟩ := Nat.exists_eq_pow_mul_and_not_dvd (Nat.ne_of_gt hc) 10 (by decide)
  have C₀ : 0<C := by
    by_contra! z
    have : C=0 := by omega
    simp [this] at eq
    omega
  have C₁ : C≠1 := fun h => nonshift a (by simpa [h] using eq)
  have pos : C%10≠0 := fun h => nd (Nat.dvd_of_mod_eq_zero h)
  obtain ⟨t,free,hit⟩ : ∃ t, SevenFree t ∧ ¬SevenFree (C*t) :=
    if h : C%10=1 then last_one C (by omega) h else last_two C (by omega)
  refine ⟨t,free,fun clean => hit (fun j => ?_)⟩
  have d := clean (a+j)
  rw [eq,Nat.mul_assoc,pow_add,←Nat.div_div_eq_div_mul,Nat.mul_div_cancel_left _ (by positivity)] at d
  exact d

theorem exists_witness_iff (c : ℕ) (hc : 0<c) :
    (∃ t, SevenFree t ∧ ¬SevenFree (c*t)) ↔ ∀ j : ℕ, c≠10^j := by
  constructor
  · rintro ⟨t,clean,hit⟩ j rfl
    exact hit (shift_free t j clean)
  · exact exists_witness c hc

end DecimalBlocks.RatioWitness
