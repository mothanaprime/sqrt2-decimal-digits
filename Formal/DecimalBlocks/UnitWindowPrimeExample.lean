import Mathlib.NumberTheory.LucasPrimality
import Mathlib.NumberTheory.Zsqrtd.Basic
import Mathlib.Tactic

/-!
# A prime Pell norm in a single decimal lag

The scale is k=2, N=100, with i=33 and d=32.  This example concerns one
lag: r=1 gives no candidate prime-stride group, and d exceeds H=10.
The Lucas witnesses below use repeated modular squaring and proof terms
checked by the kernel.  Small leaf primes are checked by trial division.
-/

namespace DecimalBlocks.UnitWindowPrimeExample

private def Checks (n a : ℕ) (q : ℕ) := (a : ZMod n) ^ ((n-1)/q) ≠ 1

/-- Each factor comes with its primality and the order test for the
fixed candidate generator.  The index records the exact product. -/
private inductive Parts (n a : ℕ) : ℕ → Prop
| one : Parts n a 1
| cons {p t : ℕ} (e : ℕ) (hp : p.Prime) (chk : Checks n a p) (rest : Parts n a t) : Parts n a (p^e*t)

private theorem pratt {n a : ℕ} (ha : (a:ZMod n)^(n-1)=1) (fac : Parts n a (n-1)) : n.Prime := by
  apply lucas_primality n a ha
  intro q hq hdiv
  suffices ∀ d, Parts n a d → q ∣ d → Checks n a q by exact this _ fac hdiv
  intro d h
  induction h with
  | one => intro h; exact False.elim (hq.not_dvd_one h)
  | @cons p t e hp chk rest ih =>
    intro h
    rcases hq.dvd_mul.mp h with left | right
    · exact (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow left) ▸ chk
    · exact ih right

/-- Check one explicitly supplied exponent in the residue ring. -/
local macro "check_power" a:num e:num : tactic => `(tactic|
  (first | change (($a : ZMod _) ^ $e = 1) | change (($a : ZMod _) ^ $e ≠ 1)) <;>
  reduce_mod_char <;> decide)

private theorem prime18223 : Nat.Prime 18223 := by
  apply pratt (a := 3)
  · check_power 3 18222
  · apply Parts.cons (p := 2) (t := 9111) 1 (by norm_num)
    · check_power 3 9111
    apply Parts.cons (p := 3) (t := 3037) 1 (by norm_num)
    · check_power 3 6074
    apply Parts.cons (p := 3037) (t := 1) 1 (by norm_num)
    · check_power 3 6
    exact .one

private theorem prime50359 : Nat.Prime 50359 := by
  apply pratt (a := 3)
  · check_power 3 50358
  · apply Parts.cons (p := 2) (t := 25179) 1 (by norm_num)
    · check_power 3 25179
    apply Parts.cons (p := 3) (t := 8393) 1 (by norm_num)
    · check_power 3 16786
    apply Parts.cons (p := 7) (t := 1199) 1 (by norm_num)
    · check_power 3 7194
    apply Parts.cons (p := 11) (t := 109) 1 (by norm_num)
    · check_power 3 4578
    apply Parts.cons (p := 109) (t := 1) 1 (by norm_num)
    · check_power 3 462
    exact .one

private theorem prime56809 : Nat.Prime 56809 := by
  apply pratt (a := 17)
  · check_power 17 56808
  · apply Parts.cons (p := 2) (t := 7101) 3 (by norm_num)
    · check_power 17 28404
    apply Parts.cons (p := 3) (t := 263) 3 (by norm_num)
    · check_power 17 18936
    apply Parts.cons (p := 263) (t := 1) 1 (by norm_num)
    · check_power 17 216
    exact .one

private theorem prime201437 : Nat.Prime 201437 := by
  apply pratt (a := 2)
  · check_power 2 201436
  · apply Parts.cons (p := 2) (t := 50359) 2 (by norm_num)
    · check_power 2 100718
    apply Parts.cons (p := 50359) (t := 1) 1 prime50359
    · check_power 2 4
    exact .one

private theorem prime378401 : Nat.Prime 378401 := by
  apply pratt (a := 6)
  · check_power 6 378400
  · apply Parts.cons (p := 2) (t := 11825) 5 (by norm_num)
    · check_power 6 189200
    apply Parts.cons (p := 5) (t := 473) 2 (by norm_num)
    · check_power 6 75680
    apply Parts.cons (p := 11) (t := 43) 1 (by norm_num)
    · check_power 6 34400
    apply Parts.cons (p := 43) (t := 1) 1 (by norm_num)
    · check_power 6 8800
    exact .one

private theorem prime535679 : Nat.Prime 535679 := by
  apply pratt (a := 7)
  · check_power 7 535678
  · apply Parts.cons (p := 2) (t := 267839) 1 (by norm_num)
    · check_power 7 267839
    apply Parts.cons (p := 11) (t := 24349) 1 (by norm_num)
    · check_power 7 48698
    apply Parts.cons (p := 13) (t := 1873) 1 (by norm_num)
    · check_power 7 41206
    apply Parts.cons (p := 1873) (t := 1) 1 (by norm_num)
    · check_power 7 286
    exact .one

private theorem prime547373 : Nat.Prime 547373 := by
  apply pratt (a := 2)
  · check_power 2 547372
  · apply Parts.cons (p := 2) (t := 136843) 2 (by norm_num)
    · check_power 2 273686
    apply Parts.cons (p := 7) (t := 19549) 1 (by norm_num)
    · check_power 2 78196
    apply Parts.cons (p := 113) (t := 173) 1 (by norm_num)
    · check_power 2 4844
    apply Parts.cons (p := 173) (t := 1) 1 (by norm_num)
    · check_power 2 3164
    exact .one

private theorem prime3427747 : Nat.Prime 3427747 := by
  apply pratt (a := 2)
  · check_power 2 3427746
  · apply Parts.cons (p := 2) (t := 1713873) 1 (by norm_num)
    · check_power 2 1713873
    apply Parts.cons (p := 3) (t := 571291) 1 (by norm_num)
    · check_power 2 1142582
    apply Parts.cons (p := 7) (t := 11659) 2 (by norm_num)
    · check_power 2 489678
    apply Parts.cons (p := 89) (t := 131) 1 (by norm_num)
    · check_power 2 38514
    apply Parts.cons (p := 131) (t := 1) 1 (by norm_num)
    · check_power 2 26166
    exact .one

private theorem prime3954971 : Nat.Prime 3954971 := by
  apply pratt (a := 2)
  · check_power 2 3954970
  · apply Parts.cons (p := 2) (t := 1977485) 1 (by norm_num)
    · check_power 2 1977485
    apply Parts.cons (p := 5) (t := 395497) 1 (by norm_num)
    · check_power 2 790994
    apply Parts.cons (p := 617) (t := 641) 1 (by norm_num)
    · check_power 2 6410
    apply Parts.cons (p := 641) (t := 1) 1 (by norm_num)
    · check_power 2 6170
    exact .one

private theorem prime10713581 : Nat.Prime 10713581 := by
  apply pratt (a := 3)
  · check_power 3 10713580
  · apply Parts.cons (p := 2) (t := 2678395) 2 (by norm_num)
    · check_power 3 5356790
    apply Parts.cons (p := 5) (t := 535679) 1 (by norm_num)
    · check_power 3 2142716
    apply Parts.cons (p := 535679) (t := 1) 1 prime535679
    · check_power 3 20
    exact .one

private theorem prime25731269 : Nat.Prime 25731269 := by
  apply pratt (a := 2)
  · check_power 2 25731268
  · apply Parts.cons (p := 2) (t := 6432817) 2 (by norm_num)
    · check_power 2 12865634
    apply Parts.cons (p := 17) (t := 378401) 1 (by norm_num)
    · check_power 2 1513604
    apply Parts.cons (p := 378401) (t := 1) 1 prime378401
    · check_power 2 68
    exact .one

private theorem prime37466489 : Nat.Prime 37466489 := by
  apply pratt (a := 3)
  · check_power 3 37466488
  · apply Parts.cons (p := 2) (t := 4683311) 3 (by norm_num)
    · check_power 3 18733244
    apply Parts.cons (p := 257) (t := 18223) 1 (by norm_num)
    · check_power 3 145784
    apply Parts.cons (p := 18223) (t := 1) 1 prime18223
    · check_power 3 2056
    exact .one

private theorem prime56338407625349 : Nat.Prime 56338407625349 := by
  apply pratt (a := 2)
  · check_power 2 56338407625348
  · apply Parts.cons (p := 2) (t := 14084601906337) 2 (by norm_num)
    · check_power 2 28169203812674
    apply Parts.cons (p := 547373) (t := 25731269) 1 prime547373
    · check_power 2 102925076
    apply Parts.cons (p := 25731269) (t := 1) 1 prime25731269
    · check_power 2 2189492
    exact .one

private theorem prime7436669806546069 : Nat.Prime 7436669806546069 := by
  apply pratt (a := 2)
  · check_power 2 7436669806546068
  · apply Parts.cons (p := 2) (t := 1859167451636517) 2 (by norm_num)
    · check_power 2 3718334903273034
    apply Parts.cons (p := 3) (t := 619722483878839) 1 (by norm_num)
    · check_power 2 2478889935515356
    apply Parts.cons (p := 11) (t := 56338407625349) 1 (by norm_num)
    · check_power 2 676060891504188
    apply Parts.cons (p := 56338407625349) (t := 1) 1 prime56338407625349
    · check_power 2 132
    exact .one

private theorem prime45602980292543928766047407 : Nat.Prime 45602980292543928766047407 := by
  apply pratt (a := 5)
  · check_power 5 45602980292543928766047406
  · apply Parts.cons (p := 2) (t := 22801490146271964383023703) 1 (by norm_num)
    · check_power 5 22801490146271964383023703
    apply Parts.cons (p := 13) (t := 1753960780482458798694131) 1 (by norm_num)
    · check_power 5 3507921560964917597388262
    apply Parts.cons (p := 139) (t := 12618422881168768335929) 1 (by norm_num)
    · check_power 5 328078994910387976734154
    apply Parts.cons (p := 1499) (t := 8417893850012520571) 1 (by norm_num)
    · check_power 5 30422268373945249343594
    apply Parts.cons (p := 56809) (t := 148178877466819) 1 prime56809
    · check_power 5 802742176284460715134
    apply Parts.cons (p := 3954971) (t := 37466489) 1 prime3954971
    · check_power 5 11530547327033226986
    apply Parts.cons (p := 37466489) (t := 1) 1 prime37466489
    · check_power 5 1217167167506513054
    exact .one

/-- The positive norm of the stated row is prime. -/
theorem norm_prime : Nat.Prime 1505239606313171369087500940636800986478921510391411534336338201 := by
  apply pratt (a := 14)
  · check_power 14 1505239606313171369087500940636800986478921510391411534336338200
  · apply Parts.cons (p := 2) (t := 188154950789146421135937617579600123309865188798926441792042275) 3 (by norm_num)
    · check_power 14 752619803156585684543750470318400493239460755195705767168169100
    apply Parts.cons (p := 3) (t := 62718316929715473711979205859866707769955062932975480597347425) 1 (by norm_num)
    · check_power 14 501746535437723789695833646878933662159640503463803844778779400
    apply Parts.cons (p := 5) (t := 2508732677188618948479168234394668310798202517319019223893897) 2 (by norm_num)
    · check_power 14 301047921262634273817500188127360197295784302078282306867267640
    apply Parts.cons (p := 201437) (t := 12454180101910865176105522989295255145768664730506407581) 1 prime201437
    · check_power 14 7472508061146519105663313793577153087461198838303844548600
    apply Parts.cons (p := 3427747) (t := 3633342863960165431143407897168389366475607660223) 1 prime3427747
    · check_power 14 439133811892526306371940793949145309288848188151404270600
    apply Parts.cons (p := 10713581) (t := 339134306630076855828448760238839783493083) 1 prime10713581
    · check_power 14 140498270962171413002571310249747585469220936528263662200
    apply Parts.cons (p := 7436669806546069) (t := 45602980292543928766047407) 1 prime7436669806546069
    · check_power 14 202407750440687344833836937862658747667033007800
    apply Parts.cons (p := 45602980292543928766047407) (t := 1) 1 prime45602980292543928766047407
    · check_power 14 33007483209584824331133892068422442600
    exact .one

def numerator : ℕ :=
  141421356237309504880168872420968393643404814442646005628943764101

def denominator : ℕ := 10^33 * (10^32-1)

def pellNorm : ℕ :=
  1505239606313171369087500940636800986478921510391411534336338201

/-- The computed signed norm is positive, with no cancellation from a
common factor between numerator and denominator. -/
theorem signed_norm : (numerator : ℤ)^2 - 2*(denominator : ℤ)^2 = pellNorm := by decide

theorem row_prime : Nat.Prime (((numerator : ℤ)^2 - 2*(denominator : ℤ)^2).natAbs) := by
  rw [signed_norm]
  exact norm_prime

theorem primitive : numerator.Coprime denominator := by decide

/-- Exact integer squaring bounds enclose the signed upper approximation
between the two isolation radii 1/(10N) and 1/N. -/
theorem error_interval :
    1 / 1000 < (numerator : ℝ) - Real.sqrt 2*denominator ∧
    (numerator : ℝ) - Real.sqrt 2*denominator < 1 / 100 := by
  have low : (1000*(numerator : ℤ)-10)^2 < 2*(1000*(denominator : ℤ))^2 := by decide
  have high : 2*(1000*(denominator : ℤ))^2 < (1000*(numerator : ℤ)-1)^2 := by decide
  have l : (1000*(numerator : ℝ)-10)^2 < 2*(1000*(denominator : ℝ))^2 := by exact_mod_cast low
  have u : 2*(1000*(denominator : ℝ))^2 < (1000*(numerator : ℝ)-1)^2 := by exact_mod_cast high
  have sq : (1000*(Real.sqrt 2*denominator))^2 = 2*(1000*(denominator : ℝ))^2 := by
    simp only [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    ring
  rw [←sq] at l u
  have hn : (10:ℝ) ≤ 1000*numerator := by exact_mod_cast (by decide : 10 ≤ 1000*numerator)
  have p : 0 ≤ 1000*(Real.sqrt 2*denominator) := by positivity
  have l' := (sq_lt_sq₀ (by linarith) p).mp l
  have u' := (sq_lt_sq₀ p (by linarith)).mp u
  constructor <;> linarith

/-- The balanced integral generator. -/
def generator : ℤ√2 :=
  ⟨42120157560485327206344966060997, 11594569129703309102426468418648⟩

/-- This is the exact 44th translate in the Pell unit orbit. -/
theorem translate_44 : generator * (⟨3,2⟩ : ℤ√2)^44 =
    ⟨(numerator : ℤ), (denominator : ℤ)⟩ := by
  let u : ℤ√2 := ⟨3,2⟩
  have h2 : u^2=⟨17,12⟩ := by decide
  have h4 : u^4=⟨577,408⟩ := by
    rw [show 4 = 2 + 2 by decide, pow_add, h2]
    decide
  have h8 : u^8=⟨665857,470832⟩ := by
    rw [show 8 = 4 + 4 by decide, pow_add, h4]
    decide
  have h16 : u^16=⟨886731088897,627013566048⟩ := by
    rw [show 16 = 8 + 8 by decide, pow_add, h8]
    decide
  have h32 : u^32=⟨1572584048032918633353217,1111984844349868137938112⟩ := by
    rw [show 32 = 16 + 16 by decide, pow_add, h16]
    decide
  change generator * u^(32+(8+4)) = _
  rw [pow_add,pow_add,h32,h8,h4]
  decide

/-- The representative in the previous identity belongs to the
specified half-open fundamental interval, certifying the exponent. -/
theorem generator_balanced :
    let z := (generator.re : ℝ) + generator.im * Real.sqrt 2
    Real.sqrt pellNorm ≤ z ∧ z < (3+2*Real.sqrt 2)*Real.sqrt pellNorm := by
  dsimp only
  have hD : (3*10^31 : ℝ)^2 < pellNorm ∧ (pellNorm : ℝ) < (4*10^31 : ℝ)^2 := by
    norm_num [pellNorm]
  have sqD : (Real.sqrt pellNorm)^2 = (pellNorm : ℝ) := Real.sq_sqrt (by positivity)
  rw [←sqD] at hD
  have lo := (sq_lt_sq₀ (by norm_num) (Real.sqrt_nonneg _)).mp hD.1
  have hi := (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mp hD.2
  have sq := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rt := Real.sqrt_nonneg (2:ℝ)
  have bound : Real.sqrt 2 < 2 := by nlinarith
  have grow : 3 * Real.sqrt pellNorm ≤ (3+2*Real.sqrt 2)*Real.sqrt pellNorm :=
    mul_le_mul_of_nonneg_right (by linarith) (Real.sqrt_nonneg _)
  norm_num [generator] at ⊢
  constructor
  · linarith
  · apply lt_of_lt_of_le _ grow
    linarith

end DecimalBlocks.UnitWindowPrimeExample
