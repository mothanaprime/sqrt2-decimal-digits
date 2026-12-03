import Mathlib.Data.Int.ModEq
import Mathlib.Tactic

namespace DecimalBlocks.SpacedBasis

/-- An arithmetic block ending at u with step p and M increments, read backwards. -/
def leftBlock (u : ℤ) (p : ℕ) (M x : ℤ) : Prop :=
  ∃ r : ℤ, 0 ≤ r ∧ r ≤ M ∧ x = u - p*r

/-- An arithmetic block starting at v with step q and N increments. -/
def rightBlock (v : ℤ) (q : ℕ) (N x : ℤ) : Prop :=
  ∃ t : ℤ, 0 ≤ t ∧ t ≤ N ∧ x = v + q*t

/-- A full period of residue classes in the first block produces one new
representation. Ordering the two terms ensures they are distinct as unordered pairs. -/
private theorem cross (p q R : ℕ) (hp : 0<p) (hq : 0<q) (cop : p.Coprime q)
    (u v M N n l : ℤ) (uv : u ≤ v) (hl : 0 ≤ l)
    (room : l + R*q - 1 ≤ M)
    (lower : 0 ≤ n-u-v+l*p)
    (upper : n-u-v+(l+R*q-1)*p ≤ N*q) :
    ∃ f : Fin R → ℤ, Function.Injective f ∧ ∀ i,
      leftBlock u p M (f i) ∧ rightBlock v q N (n-f i) ∧ f i ≤ n-f i := by
  have hq' : (0:ℤ)<q := by exact_mod_cast hq
  have hp' : (0:ℤ)<p := by exact_mod_cast hp
  obtain ⟨inv,hinv⟩ := Int.mod_coprime cop
  let target := u+v-n
  obtain ⟨b,hb0,hb1,hb⟩ := Int.existsUnique_equiv (inv*target-l) hq'
  have h0 : l+b ≡ inv*target [ZMOD (q:ℤ)] := by
    simpa only [add_sub_cancel] using hb.add_left l
  let r (i : Fin R) : ℤ := l+b+(q:ℤ)*i.val
  have hr (i : Fin R) : l ≤ r i ∧ r i ≤ l+R*q-1 := by
    have hi : (i.val:ℤ)+1 ≤ R := by exact_mod_cast i.isLt
    have le := mul_le_mul_of_nonneg_left hi hq'.le
    have pos : 0 ≤ (q:ℤ)*i.val := by positivity
    dsimp [r]
    constructor <;> linarith
  refine ⟨fun i => u-p*r i,?_,?_⟩
  · intro i j eq
    change u-p*r i = u-p*r j at eq
    have rij : r i=r j := by
      apply (mul_left_cancel₀ hp'.ne' : (p:ℤ)*r i = p*r j → r i =r j)
      linarith only [eq]
    apply Fin.ext
    have hval : (i.val:ℤ) = j.val := by
      apply (mul_left_cancel₀ hq'.ne' : (q:ℤ)*i.val = q*j.val → (i.val:ℤ)=j.val)
      simpa [r] using rij
    exact_mod_cast hval
  · intro i
    have ri : (p:ℤ)*r i ≡ target [ZMOD (q:ℤ)] := by
      have h := (Int.modEq_add_fac (i.val:ℤ) h0).mul_left (p:ℤ)
      change (p:ℤ)*r i ≡ (p:ℤ)*(inv*target) [ZMOD (q:ℤ)] at h
      exact h.trans (by simpa only [mul_assoc,one_mul] using hinv.mul_right target)
    obtain ⟨d,hd⟩ := Int.modEq_iff_dvd.mp ri
    have hprod : n-u-v+(r i)*p = (q:ℤ)*(-d) := by dsimp [target] at hd; linarith
    have bounds := hr i
    have lo : 0 ≤ n-u-v+r i*p :=
      lower.trans (by linarith only [mul_le_mul_of_nonneg_right bounds.1 hp'.le])
    have hi : n-u-v+r i*p ≤ N*q :=
      (by linarith only [mul_le_mul_of_nonneg_right bounds.2 hp'.le] :
        n-u-v+r i*p ≤ n-u-v+(l+R*q-1)*p).trans upper
    have d0 : 0 ≤ -d := by rw [hprod] at lo; exact nonneg_of_mul_nonneg_right lo hq'
    have dN : -d ≤ N := by rw [hprod,mul_comm N] at hi; exact le_of_mul_le_mul_left hi hq'
    have rpos : 0 ≤ (p:ℤ)*r i := mul_nonneg hp'.le (hl.trans bounds.1)
    have dpos : 0 ≤ (q:ℤ)*(-d) := mul_nonneg hq'.le d0
    change leftBlock u p M (u-p*r i) ∧ rightBlock v q N (n-(u-p*r i)) ∧ u-p*r i ≤ n-(u-p*r i)
    refine ⟨⟨r i,hl.trans bounds.1,bounds.2.trans room,rfl⟩,⟨-d,d0,dN,?_⟩,?_⟩ <;> linarith

/-- In the enlarged Cassels block construction every integer across the
whole target interval has at least R different unordered representations. -/
theorem block_representations (p q s R : ℕ) (hp : 0<p) (hq : 0<q) (hs : 0<s)
    (hR : 0<R) (pq : p.Coprime q) (ps : p.Coprime s)
    (u M N J n : ℤ) (hN : 0 ≤ N)
    (room : (R:ℤ)*q+R*s-2 ≤ M)
    (next : N*q+M*p ≤ J*s)
    (lower : 2*u ≤ n) (upper : n ≤ 2*(u+N*q)) :
    ∃ f : Fin R → ℤ, Function.Injective f ∧ ∀ i,
      leftBlock u p M (f i) ∧
      (rightBlock u q N (n-f i) ∨ rightBlock (u+N*q) s J (n-f i)) ∧
      f i ≤ n-f i := by
  have l0 : (1:ℤ) ≤ (R:ℤ)*q := by exact_mod_cast Nat.mul_pos hR hq
  have l1 : (1:ℤ) ≤ (R:ℤ)*s := by exact_mod_cast Nat.mul_pos hR hs
  have hprod : 0 ≤ N*(q:ℤ) := mul_nonneg hN (by positivity)
  by_cases mid : n ≤ 2*u+N*q-((R:ℤ)*q-1)*p
  · obtain ⟨f,inj,rep⟩ := cross p q R hp hq pq u u M N n 0 le_rfl le_rfl
      (by linarith only [room,l1]) (by linarith only [lower]) (by linarith only [mid])
    exact ⟨f,inj,fun i => ⟨(rep i).1,Or.inl (rep i).2.1,(rep i).2.2⟩⟩
  · have endBound :
        (((R:ℤ)*q-1)+R*s-1)*p ≤ M*p :=
        mul_le_mul_of_nonneg_right (by linarith only [room]) (by positivity)
    obtain ⟨f,inj,rep⟩ := cross p s R hp hs ps u (u+N*q) M J n ((R:ℤ)*q-1)
      (by linarith only [hprod]) (by linarith only [l0]) (by linarith only [room])
      (by linarith only [mid]) (by linarith only [endBound,upper,next])
    exact ⟨f,inj,fun i => ⟨(rep i).1,Or.inr (rep i).2.1,(rep i).2.2⟩⟩

end DecimalBlocks.SpacedBasis
