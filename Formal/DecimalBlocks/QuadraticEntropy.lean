import DecimalBlocks.RealDigits
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic

namespace DecimalBlocks.QuadraticEntropy

open Finset

/-- Cauchy--Schwarz for the finite fibers belonging to the observed words. -/
theorem word_collision_bound {α : Type*} [DecidableEq α] (S : Finset ℕ) (word : ℕ → α) :
    S.card^2 ≤ (S.image word).card *
      ((S ×ˢ S).filter (fun ij => word ij.1 = word ij.2)).card := by
  let f := fun w => (S.filter (fun i => word i = w)).card
  let W := S.image word
  let C := (S ×ˢ S).filter (fun ij => word ij.1 = word ij.2)
  have total : S.card = ∑ w ∈ W, f w :=
    card_eq_sum_card_fiberwise (fun i hi => mem_image_of_mem _ hi)
  have pair : C.card = ∑ w ∈ W, (f w)^2 := by
    have maps : ∀ ij ∈ C, word ij.1 ∈ W := fun ij hi =>
      mem_image_of_mem _ (mem_product.mp (mem_filter.mp hi).1).1
    rw [card_eq_sum_card_fiberwise maps]
    apply sum_congr rfl
    intro w _
    have eq : C.filter (fun ij => word ij.1 = w) =
        (S.filter (fun i => word i = w)) ×ˢ (S.filter (fun i => word i = w)) := by
      ext ij
      simp only [C, mem_filter, mem_product]
      aesop
    rw [eq,card_product,pow_two]
  change S.card^2 ≤ W.card*C.card
  rw [total,pair]
  exact sq_sum_le_card_mul_sum_sq

theorem seven_ninths_phase (n : ℕ) : ∃ z : ℤ, (10:ℝ)^n*(7/9) = 7/9+z := by
  induction n with
  | zero => exact ⟨0, by norm_num⟩
  | succ n ih =>
    obtain ⟨z,hz⟩ := ih
    refine ⟨10*z+7, ?_⟩
    rw [pow_succ]
    push_cast
    linarith only [hz]

/-- The rational approximant of a negative Pell solution converts a repeated
actual word into a small signed residue and a sum of two squares divisible by q. -/
theorem equal_periodic_blocks_pell (t : ℝ)
    (periodic : ∀ n : ℕ, ∃ z : ℤ, (10:ℝ)^n*t=t+z) (p q : ℤ) (hp : 0≤p) (hq : 0<q)
    (pell : p^2+1=2*q^2) (i j k N : ℕ) (hi : i≤N) (hj : j≤N)
    (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2)
    (same : radixBlock 10 i k (Real.sqrt 2-t) = radixBlock 10 j k (Real.sqrt 2-t)) :
    let a := (10:ℤ)^j-10^i
    ∃ r z : ℤ, r=p*a-q*z ∧ (10:ℤ)^k*|r|<2*q ∧ q ∣ r^2+a^2 := by
  let x : ℝ := Real.sqrt 2-t
  let a := (10:ℤ)^j-10^i
  let B := (10:ℝ)^k
  let v := (10:ℝ)^j*x
  let u := (10:ℝ)^i*x
  let s := ⌊v⌋-⌊u⌋
  have qr : 0<(q:ℝ) := by exact_mod_cast hq
  have pr : 0≤(p:ℝ) := by exact_mod_cast hp
  have equation : (p:ℝ)^2+1=2*(q:ℝ)^2 := by exact_mod_cast pell
  have sq2 := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  have rt := Real.sqrt_nonneg (2:ℝ)
  have one : 1 ≤ Real.sqrt 2 := by nlinarith
  let e := (q:ℝ)*Real.sqrt 2-p
  have mult : e*((q:ℝ)*Real.sqrt 2+p)=1 := by
    dsimp [e]
    nlinarith only [equation, congrArg (fun t : ℝ => (q:ℝ)^2*t) sq2]
  have epos : 0≤e := by
    by_contra! neg
    have t : 0≤(q:ℝ)*Real.sqrt 2+p := by positivity
    linarith [mul_nonpos_of_nonpos_of_nonneg neg.le t]
  have qe : e*(q:ℝ) ≤ 1 := by
    rw [←mult]
    exact mul_le_mul_of_nonneg_left (by nlinarith [mul_nonneg qr.le (sub_nonneg.mpr one)]) epos
  have yij : |(a:ℝ)| ≤ (10:ℝ)^N := by
    have l := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hi
    have r := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 10) hj
    dsimp [a]; push_cast
    exact abs_le.mpr ⟨by linarith [show (0:ℝ)≤10^j by positivity],
      by linarith [show (0:ℝ)≤10^i by positivity]⟩
  have err : B*|(a:ℝ)| * e ≤ q := by
    have big : B*|(a:ℝ)| ≤ (q:ℝ)^2 :=
      (mul_le_mul_of_nonneg_left yij (by dsimp [B]; positivity)).trans (by
        dsimp [B]; rw [pow_add] at scale; linarith only [scale])
    have t := mul_le_mul_of_nonneg_right big epos
    nlinarith only [t,mul_le_mul_of_nonneg_left qe qr.le]
  rw [radixBlock_eq_floor_fract,radixBlock_eq_floor_fract] at same
  change ⌊B*Int.fract u⌋ = ⌊B*Int.fract v⌋ at same
  have m1 := Int.floor_le (B*Int.fract u)
  have m2 := Int.lt_floor_add_one (B*Int.fract u)
  have m3 := Int.floor_le (B*Int.fract v)
  have m4 := Int.lt_floor_add_one (B*Int.fract v)
  rw [same] at m1 m2
  have small : |B*(Int.fract v-Int.fract u)| < 1 := by
    apply abs_lt.mpr
    constructor <;> linarith only [m1,m2,m3,m4]
  obtain ⟨zj,phj⟩ := periodic j
  obtain ⟨zi,phi⟩ := periodic i
  let z := s+zj-zi
  let r := p*a-q*z
  have diff : Int.fract v-Int.fract u = (a:ℝ)*Real.sqrt 2-z := by
    change v-(⌊v⌋:ℝ)-(u-(⌊u⌋:ℝ)) = _-((s+zj-zi:ℤ):ℝ)
    simp only [Int.cast_sub,Int.cast_add,s]
    have ca : (a:ℝ)=(10:ℝ)^j-10^i := by dsimp [a]; push_cast; rfl
    rw [ca]
    change (10:ℝ)^j*(Real.sqrt 2-t) - _ - ((10:ℝ)^i*(Real.sqrt 2-t)-_) =
      ((10:ℝ)^j-10^i)*Real.sqrt 2-(_+_-_)
    linarith only [phj,phi]
  have repr : B*(r:ℝ) = (q:ℝ)*(B*(Int.fract v-Int.fract u))-B*(a:ℝ)*e := by
    rw [diff]
    dsimp [r,e]
    push_cast
    ring
  have upper : B*|(r:ℝ)| < 2*q := by
    have bpos : 0≤B := by dsimp [B]; positivity
    rw [←abs_of_nonneg bpos,←abs_mul,repr]
    have tr := abs_sub ((q:ℝ)*(B*(Int.fract v-Int.fract u))) (B*(a:ℝ)*e)
    rw [abs_mul (q:ℝ),abs_of_pos qr,abs_mul (B*(a:ℝ)),abs_mul B (a:ℝ),
      abs_of_nonneg bpos,abs_of_nonneg epos] at tr
    linarith only [tr,err,mul_lt_mul_of_pos_left small qr]
  refine ⟨r,z,rfl,?_,?_⟩
  · dsimp [B] at upper
    exact_mod_cast upper
  · refine ⟨2*q*a^2-2*p*a*z+q*z^2,?_⟩
    change (p*a-q*z)^2+a^2=_
    nlinarith only [congrArg (fun t : ℤ => t*a^2) pell]

/-- Specialization to the shift selecting the repeating decimal .777... . -/
theorem equal_blocks_pell (p q : ℤ) (hp : 0≤p) (hq : 0<q)
    (pell : p^2+1=2*q^2) (i j k N : ℕ) (hi : i≤N) (hj : j≤N)
    (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2)
    (same : radixBlock 10 i k (Real.sqrt 2-7/9) = radixBlock 10 j k (Real.sqrt 2-7/9)) :
    let a := (10:ℤ)^j-10^i
    ∃ r z : ℤ, r=p*a-q*z ∧ (10:ℤ)^k*|r|<2*q ∧ q ∣ r^2+a^2 :=
  equal_periodic_blocks_pell (7/9) seven_ninths_phase p q hp hq pell i j k N hi hj scale same

/-- Ordered pairs in the initial sample whose signed Pell residues are close. -/
noncomputable def closePairs (p q : ℤ) (N k : ℕ) : Finset (ℕ × ℕ) := by
  classical
  exact ((range N) ×ˢ (range N)).filter fun ij =>
    ∃ z : ℤ, (10:ℤ)^k * |p*(10^ij.2-10^ij.1)-q*z| < 2*q

/-- The signed modular pair count gives a lower bound on the number of distinct
actual length-k decimal blocks in the first N positions of the shifted root. -/
theorem pell_word_bound (p q : ℤ) (hp : 0≤p) (hq : 0<q)
    (pell : p^2+1=2*q^2) (N k : ℕ) (scale : (10:ℝ)^(N+k) ≤ (q:ℝ)^2) :
    let word := fun i => radixBlock 10 i k (Real.sqrt 2-7/9)
    N^2 ≤ ((range N).image word).card * (closePairs p q N k).card := by
  classical
  let word := fun i => radixBlock 10 i k (Real.sqrt 2-7/9)
  have sub : ((range N ×ˢ range N).filter (fun ij => word ij.1 = word ij.2))
        ⊆ closePairs p q N k := by
    intro ij hij
    obtain ⟨mem, eq⟩ := mem_filter.mp hij
    obtain ⟨hi,hj⟩ := mem_product.mp mem
    obtain ⟨r,z,repr,near,_⟩ := equal_blocks_pell p q hp hq pell ij.1 ij.2 k N
      (mem_range.mp hi).le (mem_range.mp hj).le scale eq
    exact mem_filter.mpr ⟨mem,z,repr ▸ near⟩
  simpa [word] using (word_collision_bound (range N) word).trans
    (Nat.mul_le_mul_left _ (card_le_card sub))

/-- Consecutive integer squares certify a prefix of the shifted square root. -/
theorem shifted_floor_of_squares (A D : ℕ)
    (lo : (9*A+7*D)^2 ≤ 162*D^2) (hi : 162*D^2 < (9*A+7*D+9)^2) :
    ⌊(D:ℝ)*(Real.sqrt 2-7/9)⌋ = (A:ℤ) := by
  have lo' : (9*(A:ℝ)+7*D)^2 ≤ 162*(D:ℝ)^2 := by exact_mod_cast lo
  have hi' : 162*(D:ℝ)^2 < (9*(A:ℝ)+7*D+9)^2 := by exact_mod_cast hi
  have square : (9*(D:ℝ)*Real.sqrt 2)^2 = 162*(D:ℝ)^2 := by
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]; ring
  rw [←square] at lo' hi'
  have l := le_of_sq_le_sq lo' (by positivity : 0≤9*(D:ℝ)*Real.sqrt 2)
  have u : 9*(D:ℝ)*Real.sqrt 2 < 9*(A:ℝ)+7*D+9 := by
    by_contra! neg
    exact (not_le_of_gt hi') (pow_le_pow_left₀ (by positivity) neg 2)
  apply Int.floor_eq_iff.mpr
  push_cast
  constructor <;> linarith

end DecimalBlocks.QuadraticEntropy
