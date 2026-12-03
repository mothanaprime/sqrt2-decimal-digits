import Mathlib.Tactic

namespace DecimalBlocks.InversePowerCoverage

/-- The inverse branches for `2^j` use actual tails of the original decimal. -/
theorem complementary_tail (x : ℝ) (n j : ℕ) :
    Int.fract ((5:ℝ)^j * Int.fract ((2:ℝ)^j * 10^n * x)) =
      Int.fract ((10:ℝ)^(n+j) * x) := by
  let z : ℝ := 2^j * 10^n * x
  have hpow : (5:ℝ)^j * 2^j = 10^j := by rw [← mul_pow]; norm_num
  have eq : (10:ℝ)^(n+j)*x = 5^j*Int.fract z + (((5:ℤ)^j * ⌊z⌋ : ℤ) : ℝ) := by
    rw [Int.fract,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,pow_add,←hpow]
    dsimp only [z]
    ring
  change Int.fract ((5:ℝ)^j*Int.fract z) = _
  rw [eq,Int.fract_add_intCast]

/-- An input cylinder for the fractional part of `qy`, together with the
inverse-branch integer, permits just two adjacent output labels. -/
theorem two_inverse_labels (y : ℝ) (q K D : ℕ) (hq : 0 < q) (hK : 0 < K)
    (hD : 0 < D) (fit : K ≤ q * D) :
    let A : ℤ := ⌊(D : ℝ) * Int.fract ((q : ℝ) * y)⌋
    let v : ℤ := ⌊(q : ℝ) * y⌋
    let left : ℤ := ⌊(K : ℝ) * ((D : ℝ) * v + A) / (q * D : ℝ)⌋
    ⌊(K : ℝ) * y⌋ = left ∨ ⌊(K : ℝ) * y⌋ = left + 1 := by
  let A : ℤ := ⌊(D : ℝ) * Int.fract ((q : ℝ) * y)⌋
  let v : ℤ := ⌊(q : ℝ) * y⌋
  let t : ℝ := (K : ℝ) * ((D : ℝ) * v + A) / ((q : ℝ) * D)
  change ⌊(K : ℝ) * y⌋ = ⌊t⌋ ∨ ⌊(K : ℝ) * y⌋ = ⌊t⌋ + 1
  have den : 0 < (q : ℝ) * D := by positivity
  have kpos : 0 < (K : ℝ) := by exact_mod_cast hK
  have fits : (K : ℝ) ≤ (q : ℝ) * D := by exact_mod_cast fit
  have fl : (A : ℝ) ≤ (D : ℝ) * ((q : ℝ)*y-v) ∧
      (D : ℝ) * ((q : ℝ)*y-v) < (A : ℝ) + 1 := Int.floor_eq_iff.mp rfl
  have lo : t ≤ (K : ℝ)*y := by
    apply (div_le_iff₀ den).mpr
    nlinarith only [mul_le_mul_of_nonneg_left fl.1 kpos.le]
  have hi : (K : ℝ)*y < t + 1 := by
    dsimp only [t]
    rw [div_add_one den.ne', lt_div_iff₀ den]
    nlinarith only [mul_lt_mul_of_pos_left fl.2 kpos,fits]
  have hlo := Int.floor_le_floor lo
  have hhi := Int.floor_le_floor hi.le
  rw [Int.floor_add_one] at hhi
  omega

/-- The inverse local rule bounds the number of output labels for any
finite collection of sample points whose coarse input labels belong to S. -/
theorem inverse_cover_card (q K D : ℕ) (hq : 0 < q) (hK : 0 < K)
    (hD : 0 < D) (fit : K ≤ q*D) (Y : Finset ℝ) (S : Finset ℤ)
    (unit : ∀ y ∈ Y, 0 ≤ y ∧ y < 1)
    (input : ∀ y ∈ Y, ⌊(D:ℝ) * Int.fract ((q:ℝ)*y)⌋ ∈ S) :
    (Y.image fun y => ⌊(K:ℝ)*y⌋).card ≤ 2*q*S.card := by
  classical
  let V := Finset.Ico (0:ℤ) q
  let choices := (V ×ˢ S) ×ˢ ({0,1}:Finset ℤ)
  let label (p : (ℤ × ℤ) × ℤ) : ℤ :=
    ⌊(K:ℝ)*((D:ℝ)*p.1.1+p.1.2)/((q:ℝ)*D)⌋ + p.2
  have sub : Y.image (fun y => ⌊(K:ℝ)*y⌋) ⊆ choices.image label := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hz
    have vmem : ⌊(q:ℝ)*y⌋ ∈ V := by
      apply Finset.mem_Ico.mpr
      refine ⟨Int.floor_nonneg.mpr (mul_nonneg (Nat.cast_nonneg _) (unit y hy).1), ?_⟩
      apply Int.floor_lt.mpr
      simpa using mul_lt_mul_of_pos_left (unit y hy).2 (show (0:ℝ)<q by exact_mod_cast hq)
    have pair : (⌊(q:ℝ)*y⌋,⌊(D:ℝ)*Int.fract ((q:ℝ)*y)⌋) ∈ V ×ˢ S :=
      Finset.mem_product.mpr ⟨vmem,input y hy⟩
    rcases two_inverse_labels y q K D hq hK hD fit with he | he
    · exact Finset.mem_image.mpr ⟨((_,_),0),Finset.mem_product.mpr ⟨pair,by simp⟩,by simpa [label] using he.symm⟩
    · exact Finset.mem_image.mpr ⟨((_,_),1),Finset.mem_product.mpr ⟨pair,by simp⟩,by simpa [label] using he.symm⟩
  calc
    _ ≤ (choices.image label).card := Finset.card_le_card sub
    _ ≤ choices.card := Finset.card_image_le
    _ = _ := by simp [choices,V,Finset.card_product]; ring

end DecimalBlocks.InversePowerCoverage
