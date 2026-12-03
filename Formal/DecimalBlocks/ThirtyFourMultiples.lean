import DecimalBlocks.ThirtyFour

namespace DecimalBlocks.ThirtyFour

/-- Five-digit windows separate all products up to 49 on an isolated-two tail. -/
private noncomputable def fiveWindow (x : ℝ) (n : ℕ) : ℕ := decimalPrefix x (n+5) % 100000

private theorem fiveWindow_forces_digit (x : ℝ) (hx : 0 ≤ x) (n m d : ℕ) (hm : 0 < m)
    (hsame : m * fiveWindow x n / 10000 = (m * (fiveWindow x n + 1) - 1) / 10000)
    (hdigit : m * fiveWindow x n / 10000 % 10 = d) :
    decimalDigit ((m : ℝ) * x) n = d := by
  let t := (10 : ℝ)^n * x
  have ht : 0 ≤ t := by dsimp [t]; positivity
  let A : ℕ := ⌊100000 * t⌋₊
  let w := A % 100000
  let a := A / 100000
  let R := m * w / 10000
  have hA : decimalPrefix x (n + 5) = A := by
    dsimp [decimalPrefix, A, t]
    congr 1
    rw [pow_add]
    ring
  have hw : fiveWindow x n = w := by rw [fiveWindow, hA]
  rw [hw] at hsame hdigit
  have hlow : 10000 * R ≤ m * w := by dsimp [R]; omega
  have hhigh : m * (w+1) ≤ 10000 * (R+1) := by dsimp [R]; omega
  have hlow' : (10000 : ℝ) * R ≤ (m : ℝ) * w := by exact_mod_cast hlow
  have hhigh' : (m : ℝ) * ((w : ℝ) + 1) ≤ 10000 * ((R : ℝ) + 1) := by exact_mod_cast hhigh
  have hsplit : A = w + 100000 * a := (Nat.mod_add_div A 100000).symm
  have hsplit' : (A : ℝ) = (w : ℝ) + 100000 * (a : ℝ) := by exact_mod_cast hsplit
  have hlo : (A : ℝ) ≤ 100000 * t := Nat.floor_le (by positivity)
  have hhi : 100000 * t < (A : ℝ) + 1 := Nat.lt_floor_add_one _
  rw [hsplit'] at hlo hhi
  have hlo' := mul_le_mul_of_nonneg_left hlo (Nat.cast_nonneg (α := ℝ) m)
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hhi' := mul_lt_mul_of_pos_left hhi hm'
  have hval : ⌊10 * (m : ℝ) * t⌋₊ = 10 * (m * a) + R := by
    apply (Nat.floor_eq_iff (by positivity)).2
    push_cast
    constructor <;> nlinarith only [hlow', hhigh', hlo', hhi']
  have he : decimalPrefix ((m : ℝ) * x) (n+1) = ⌊10 * (m : ℝ) * t⌋₊ := by
    dsimp [decimalPrefix, t]
    congr 1
    rw [pow_succ]
    ring
  rw [decimalDigit, he, hval]
  change m * w / 10000 % 10 = d at hdigit
  change R % 10 = d at hdigit
  omega

private def legalFive : List ℕ :=
  [0,2,20,200,202,2000,2002,2020,20000,20002,20020,20200,20202]

private theorem legal_digits (a b c d e : ℕ)
    (ha : a=0 ∨ a=2) (hb : b=0 ∨ b=2) (hc : c=0 ∨ c=2) (hd : d=0 ∨ d=2)
    (he : e=0 ∨ e=2) (hab : a=2 → b=0) (hbc : b=2 → c=0)
    (hcd : c=2 → d=0) (hde : d=2 → e=0) :
    let u := 10000*a+1000*b+100*c+10*d+e
    u ∈ legalFive ∧ u/1000%10=b := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> rcases he with rfl|rfl <;>
    norm_num [legalFive] at *

private theorem five_of_isolated {x : ℝ} {N : ℕ}
    (s : ∀ n ≥ N, (decimalDigit x n = 0 ∨ decimalDigit x n = 2) ∧
      (decimalDigit x n = 2 → decimalDigit x (n+1) = 0))
    (n : ℕ) (hn : N≤n) : fiveWindow x n ∈ legalFive ∧
      fiveWindow x n / 1000 % 10 = decimalDigit x (n+1) := by
  have step (j : ℕ) : decimalPrefix x (j+1) = 10*decimalPrefix x j + decimalDigit x j := by
    have h := decimalPrefix_succ_div x j
    unfold decimalDigit
    omega
  obtain ⟨d0,e0⟩ := s n hn
  obtain ⟨d1,e1⟩ := s (n+1) (by omega)
  obtain ⟨d2,e2⟩ := s (n+2) (by omega)
  obtain ⟨d3,e3⟩ := s (n+3) (by omega)
  obtain ⟨d4,_⟩ := s (n+4) (by omega)
  have h0 := step n
  have h1 := step (n+1)
  have h2 := step (n+2)
  have h3 := step (n+3)
  have h4 := step (n+4)
  change decimalPrefix x (n+2) = _ at h1
  change decimalPrefix x (n+3) = _ at h2
  change decimalPrefix x (n+4) = _ at h3
  change decimalPrefix x (n+5) = _ at h4
  change decimalDigit x (n+1)=2 → decimalDigit x (n+2)=0 at e1
  change decimalDigit x (n+2)=2 → decimalDigit x (n+3)=0 at e2
  change decimalDigit x (n+3)=2 → decimalDigit x (n+4)=0 at e3
  let u := 10000*decimalDigit x n + 1000*decimalDigit x (n+1) +
           100*decimalDigit x (n+2) + 10*decimalDigit x (n+3) + decimalDigit x (n+4)
  have value : decimalPrefix x (n+5) = 100000*decimalPrefix x n + u := by dsimp [u]; omega
  have cap : u < 100000 := by dsimp [u]; omega
  have actual : fiveWindow x n = u := by simp [fiveWindow,value,Nat.mod_eq_of_lt cap]
  rw [actual]
  exact legal_digits _ _ _ _ _ d0 d1 d2 d3 d4 e0 e1 e2 e3

/-- If the first 34 multiples have only finitely many sevens, all later
positions of all multiples through 49 have a synchronized seven test. -/
theorem synchronized_sevens (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (miss : ¬HasBlockMultiplier 10 1 34 7 x) :
    ∃ N, ∀ n ≥ N, ∀ m : ℕ, 1≤m → m≤49 →
      (decimalDigit ((m : ℝ)*x) n = 7 ↔ 35≤m ∧ m≤39 ∧ decimalDigit x (n+1)=2) := by
  obtain ⟨N,s⟩ := isolated_of_no_seven x hx irr miss
  refine ⟨N,fun n hn m hm hM => ?_⟩
  obtain ⟨legal,second⟩ := five_of_isolated s n hn
  have cert : ∀ i : Fin 50, legalFive.all (fun w => decide (
      i.val*w/10000=(i.val*(w+1)-1)/10000 ∧
      ((i.val*w/10000%10 = 7) ↔ (35 ≤ i.val) ∧ (i.val ≤ 39) ∧ (w/1000%10 = 2)))) = true := by decide +kernel
  obtain ⟨hfloor,hseven⟩ := (decide_eq_true_eq.mp (List.all_eq_true.mp (cert ⟨m,by omega⟩) _ legal))
  have h := fiveWindow_forces_digit x hx n m _ hm hfloor rfl
  rw [h,←second]
  exact hseven

/-- Among the first 49 multiples, precisely multipliers 35,...,39 have
infinitely many sevens, provided the first 34 all eventually miss. -/
theorem frequent_sevens_through_49 (x : ℝ) (hx : 0 ≤ x) (irr : Irrational x)
    (miss : ¬HasBlockMultiplier 10 1 34 7 x) (m : ℕ) (hm : 1≤m) (hM : m≤49) :
    (∀ N : ℕ, ∃ n ≥ N, decimalDigit ((m:ℝ)*x) n = 7) ↔ 35≤m ∧ m≤39 := by
  obtain ⟨cut, sync⟩ := synchronized_sevens x hx irr miss
  obtain ⟨tail,s⟩ := isolated_of_no_seven x hx irr miss
  constructor
  · intro occ
    obtain ⟨n,hn,hit⟩ := occ cut
    obtain ⟨lo,hi,_⟩ := (sync n hn m hm hM).mp hit
    exact ⟨lo,hi⟩
  · rintro ⟨lo,hi⟩ N
    have twos (T : ℕ) : ∃ n ≥ T, decimalDigit x n = 2 := by
      by_contra! nowhere
      apply not_irrational_of_eventuallyConstant_decimalDigit hx _ irr
      refine ⟨max T tail,0,fun n hn => ?_⟩
      exact ((s n (by omega)).1).resolve_right (nowhere n (by omega))
    obtain ⟨j,hj,two⟩ := twos (max N cut + 1)
    refine ⟨j-1,by omega,(sync (j-1) (by omega) m hm hM).mpr ⟨lo,hi,?_⟩⟩
    rwa [show j-1+1=j by omega]

end DecimalBlocks.ThirtyFour
