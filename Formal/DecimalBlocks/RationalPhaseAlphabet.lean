import Mathlib.Tactic
import DecimalBlocks.RealDigits

namespace DecimalBlocks.RationalPhaseAlphabet

/-- Appending an input digit appends precisely one digit to the quotient. -/
theorem append_div {B q : ℕ} (hq : 0 < q) (u e : ℕ) :
    (B * u + e) / q = B * (u / q) + (B * (u % q) + e) / q := by
  have split : B * u + e = (B * (u % q) + e) + q * (B * (u / q)) := by
    calc B * u + e = B * (u%q + q*(u/q)) + e := by rw [Nat.mod_add_div]
         _ = _ := by ring
  rw [split, Nat.add_mul_div_left _ _ hq, Nat.add_comm]

/-- The quotient digit stays in the base-B alphabet. -/
theorem digit_lt {B q r e : ℕ} (hq : 0 < q) (hr : r < q) (he : e < B) :
    (B * r + e) / q < B := by
  apply (Nat.div_lt_iff_lt_mul hq).mpr
  calc B * r + e < B * (r+1) := by rw [Nat.mul_succ]; omega
       _ ≤ B * q := Nat.mul_le_mul_left _ hr

/-- If q divides B−1, the new phase is obtained by adding the input digit. -/
theorem next_phase {B q : ℕ} (hB : 1 ≤ B) (hd : q ∣ B-1) (r e : ℕ) :
    (B*r+e)%q = (r+e)%q := by
  obtain ⟨a,ha⟩ := hd
  have h : B = 1+q*a := by omega
  rw [h, show (1+q*a)*r+e = (r+e) + q*(a*r) by ring, Nat.add_mul_mod_self_left]

/-- The same translation law holds after reading a whole block of k letters;
u is the numerical value of that block, so leading zeroes are allowed. -/
theorem block_phase {B q : ℕ} (hB : 1 ≤ B) (hd : q ∣ B-1) (k r u : ℕ) :
    (B^k*r+u)%q = (r+u)%q := by
  have h : B ≡ 1 [MOD q] := by
    simpa using next_phase hB hd 1 0
  have hk : B^k ≡ 1 [MOD q] := by simpa using h.pow k
  simpa using (hk.mul_right r).add_right u

/-- A digit w occurs at some phase exactly for the q consecutive cyclic
input letters beginning at qw.  This equivalence works for every q>0,
independently of the phase-update condition. -/
theorem reachable_iff {B q w e : ℕ} (hB : 0 < B) (hq : 0 < q)
    (hw : w < B) (he : e < B) :
    (∃ r < q, (B*r+e)/q = w) ↔ (∃ t < q, (q*w+t)%B = e) := by
  constructor
  · rintro ⟨r, _, hr⟩
    refine ⟨(B*r+e)%q, Nat.mod_lt _ hq, ?_⟩
    have eqn := Nat.mod_add_div (B*r+e) q
    rw [hr, Nat.add_comm] at eqn
    rw [eqn, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt he]
  · rintro ⟨t,ht,het⟩
    refine ⟨(q*w+t)/B, (Nat.div_lt_iff_lt_mul hB).mpr ?_, ?_⟩
    · calc q*w+t < q*(w+1) := by rw [Nat.mul_succ]; omega
           _ ≤ q*B := Nat.mul_le_mul_left q hw
    · have eqn := Nat.mod_add_div (q*w+t) B
      rw [het, Nat.add_comm] at eqn
      rw [eqn, Nat.add_comm, Nat.add_mul_div_left _ _ hq, Nat.div_eq_of_lt ht, Nat.zero_add]

/-- When q≤B the cyclic interval of forbidden input letters has exactly q
distinct members, including when it wraps through zero. -/
theorem forbidden_card {B q : ℕ} (hqB : q ≤ B) (w : ℕ) :
    ((Finset.range q).image (fun t => (q*w+t)%B)).card = q := by
  rw [Finset.card_image_of_injOn, Finset.card_range]
  intro a ha b hb h
  have c : a ≡ b [MOD B] := Nat.ModEq.add_left_cancel' (q*w) h
  change a%B = b%B at c
  exact (Nat.mod_eq_of_lt ((Finset.mem_range.mp ha).trans_le hqB)).symm.trans
    (c.trans (Nat.mod_eq_of_lt ((Finset.mem_range.mp hb).trans_le hqB)))

/-- Recover the last digit of a quotient after adding a multiple of the base. -/
private theorem last_digit {B q : ℕ} (hB : 0 < B) (hq : 0 < q) (U s : ℕ) :
    ((U+B*s)/q)%B = (B*((U/B+s)%q)+U%B)/q := by
  have hu : U+B*s = B*(U/B+s)+U%B := by
    have split := Nat.mod_add_div U B
    rw [Nat.mul_add]
    omega
  rw [hu, append_div hq, Nat.add_comm, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (digit_lt hq (Nat.mod_lt _ hq) (Nat.mod_lt _ hB))]

/-- At position n a block in (z+j)/q follows the phase of the genuine
base-b prefix integer of z.  This includes positions on cylinder boundaries. -/
theorem translated_block {b q : ℕ} (hb : 2 ≤ b) (hq : 0 < q)
    (n k j : ℕ) (z : ℝ) (hz : 0 ≤ z) :
    let U := ⌊(b:ℝ)^(n+k)*z⌋₊
    radixBlock b n k ((z+j)/q) =
      (((b^k * ((U/b^k+b^n*j)%q) + U%b^k)/q : ℕ) : ℤ) := by
  dsimp only
  rw [radixBlock_eq_prefix_mod b n k hb _ (by positivity)]
  have eqn : (b:ℝ)^(n+k)*((z+j)/q) =
      ((b:ℝ)^(n+k)*z + ((b^(n+k)*j:ℕ):ℝ))/q := by push_cast; ring
  rw [eqn, Nat.floor_div_natCast, Nat.floor_add_natCast (by positivity),
    show b^(n+k)*j = b^k*(b^n*j) by rw [pow_add]; ring,
    last_digit (pow_pos (by omega : 0 < b) k) hq]

/-- Multiplication by a unit and translation permute the q phases. -/
private theorem phase_surjective {q c : ℕ} (hq : 0 < q) (hc : q.Coprime c)
    (a r : ℕ) (hr : r < q) : ∃ j < q, (a+c*j)%q = r := by
  let f : Fin q → Fin q := fun j => ⟨(a+c*j.val)%q, Nat.mod_lt _ hq⟩
  have hf : Function.Injective f := by
    intro i j h
    have eqn : a+c*(i:ℕ) ≡ a+c*(j:ℕ) [MOD q] := congrArg Fin.val h
    have hij := Nat.ModEq.cancel_left_of_coprime hc (eqn.add_left_cancel' a)
    apply Fin.ext
    simpa [Nat.ModEq, Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using hij
  obtain ⟨j,hj⟩ := Finite.surjective_of_injective hf ⟨r,hr⟩
  exact ⟨j.val, j.isLt, congrArg Fin.val hj⟩

/-- Exact criterion for a real translate to exhibit the word w at position n.
The right side refers only to the block of z at that same position. -/
theorem translated_block_iff_of_coprime {b q w : ℕ} (hb : 2 ≤ b) (hq : 0 < q)
    (hc : b.Coprime q) (n k : ℕ) (hw : w < b^k) (z : ℝ) (hz : 0 ≤ z) :
    (∃ j < q, radixBlock b n k ((z+j)/q) = (w:ℤ)) ↔
      ∃ t < q, radixBlock b n k z = (((q*w+t)%b^k : ℕ):ℤ) := by
  let B := b^k
  let U := ⌊(b:ℝ)^(n+k)*z⌋₊
  have hB : 0 < B := pow_pos (by omega : 0 < b) k
  rw [radixBlock_eq_prefix_mod b n k hb _ hz]
  constructor
  · rintro ⟨j,_,hj⟩
    rw [translated_block hb hq n k j z hz] at hj
    have hh : (B*((U/B+b^n*j)%q)+U%B)/q = w := Int.ofNat_inj.mp hj
    obtain ⟨t,ht,he⟩ := (reachable_iff hB hq hw (Nat.mod_lt U hB)).mp
      ⟨_, Nat.mod_lt _ hq, hh⟩
    exact ⟨t,ht, congrArg Int.ofNat he.symm⟩
  · rintro ⟨t,ht,h⟩
    have he : (q*w+t)%B=U%B := Int.ofNat_inj.mp h.symm
    obtain ⟨r,hr,hwit⟩ := (reachable_iff hB hq hw (Nat.mod_lt U hB)).mpr ⟨t,ht,he⟩
    obtain ⟨j,hj,hrj⟩ := phase_surjective hq (hc.pow_left n).symm (U/B) r hr
    refine ⟨j,hj,?_⟩
    rw [translated_block hb hq n k j z hz]
    change (((B*((U/B+b^n*j)%q)+U%B)/q:ℕ):ℤ) = (w:ℤ)
    rw [hrj, hwit]

theorem translated_block_iff {b q w : ℕ} (hb : 2 ≤ b) (hq : 0 < q)
    (hd : q ∣ b-1) (n k : ℕ) (hw : w < b^k) (z : ℝ) (hz : 0 ≤ z) :
    (∃ j < q, radixBlock b n k ((z+j)/q) = (w:ℤ)) ↔
      ∃ t < q, radixBlock b n k z = (((q*w+t)%b^k : ℕ):ℤ) := by
  have hc : b.Coprime q := Nat.coprime_of_mul_modEq_one 1
    (by simpa [Nat.ModEq] using next_phase (by omega : 1 ≤ b) hd 1 0)
  exact translated_block_iff_of_coprime hb hq hc n k hw z hz

/-- An injection preserving a finite subset also reflects membership in it.
Only the subset itself needs to be finite. -/
theorem mem_of_injective_mapsTo {α : Type*} {H : Set α} {A : α → α}
    (hH : H.Finite) (hinj : Function.Injective A) (hA : Set.MapsTo A H H)
    {x : α} (hx : A x ∈ H) : x ∈ H := by
  classical
  letI := hH.fintype
  let f : H → H := fun u => ⟨A u.val, hA u.property⟩
  have hf : Function.Injective f := fun u v h => Subtype.ext (hinj (congrArg Subtype.val h))
  obtain ⟨y,hy⟩ := Finite.surjective_of_injective hf ⟨A x,hx⟩
  have hxy : y.val = x := hinj (congrArg Subtype.val hy)
  exact hxy ▸ y.property

/-- A residue set stable under u ↦ a+cu and containing a contains zero
whenever c is a unit modulo q. -/
theorem zero_mem_affine {q : ℕ} [NeZero q] {a c : ZMod q} {H : Set (ZMod q)}
    (hc : IsUnit c) (hA : ∀ u ∈ H, a + c*u ∈ H) (ha : a ∈ H) : 0 ∈ H := by
  apply mem_of_injective_mapsTo H.toFinite (A := fun u => a+c*u) _ hA (by simpa)
  intro u v huv
  exact hc.mul_right_inj.mp (add_left_cancel huv)

end DecimalBlocks.RationalPhaseAlphabet
