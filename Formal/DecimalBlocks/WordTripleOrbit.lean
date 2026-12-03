import DecimalBlocks.WordTripleSharedNorm

namespace DecimalBlocks.WordTripleOrbit

open WordTripleSharedNorm

/-- A pair of inputs with the same left word supplies a secant of a putative
orbit of sum targets. Two secants may use different left words. Eliminating
the common orbit phase y forces the determinant to vanish under separation. -/
theorem parallel_secants (x y : ℝ) (a b A B u v : ℤ) (δ : ℝ)
    (one : |(a:ℝ)*y-(b:ℝ)*x-u| ≤ δ)
    (two : |(A:ℝ)*y-(B:ℝ)*x-v| ≤ δ)
    (sep : a*B-A*b ≠ 0 → ∀ z : ℤ, (|(a:ℝ)|+|(A:ℝ)|)*δ <
      |((a*B-A*b:ℤ):ℝ)*x-z|) : a*B-A*b = 0 := by
  let z := A*u-a*v
  have eq : ((a*B-A*b:ℤ):ℝ)*x-(z:ℝ) =
      (A:ℝ)*((a:ℝ)*y-(b:ℝ)*x-u) - (a:ℝ)*((A:ℝ)*y-(B:ℝ)*x-v) := by
    dsimp [z]; push_cast; ring
  have bd : |((a*B-A*b:ℤ):ℝ)*x-(z:ℝ)| ≤ (|(a:ℝ)|+|(A:ℝ)|)*δ := by
    rw [eq]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul,abs_mul,add_mul,add_comm (abs (a:ℝ) * δ)]
    exact add_le_add (mul_le_mul_of_nonneg_left one (abs_nonneg _))
      (mul_le_mul_of_nonneg_left two (abs_nonneg _))
  by_contra h
  exact (not_lt_of_ge bd) (sep h z)

/-- Three distinct index labels on one line with increasing times force the
line through the origin and give the shared offset as equalities of indices. -/
theorem three_on_diagonal (t p q i j k : ℕ) (hp : 0<p) (hq : p<q) (hij : i ≠ j)
    (h : ((10:ℤ)^(t+q)-10^t)*(10^j-10^i) =
      ((10:ℤ)^(t+p)-10^t)*(10^k-10^i)) : p+i=j ∧ q+i=k := by
  have geom : (10:ℤ)^t*shortFreq p q i j k = 0 := by
    simp only [shortFreq]
    simp only [pow_add] at h
    linear_combination h
  exact zero_shortFreq hp hq hij ((mul_eq_zero.mp geom).resolve_left (by positivity))

/-- Secants lying on two recovered diagonals can be parallel only when their
index offsets agree. The time and index need not be ordered relative to each other. -/
theorem same_offset {t i T I d e : ℕ} (hd : 0<d) (he : 0<e)
    (par : ((10:ℤ)^(t+d)-10^t)*(10^(I+e)-10^I) =
        (10^(T+e)-10^T)*(10^(i+d)-10^i)) : t+I=T+i := by
  have nz (k : ℕ) (hk : 0<k) : (10:ℤ)^k - 1 ≠ 0 := by
    have := one_lt_pow₀ (show (1:ℤ) < 10 by norm_num) (Nat.ne_of_gt hk)
    omega
  have eq : ((10:ℤ)^(t+I)-10^(T+i))*((10:ℤ)^d-1)*((10:ℤ)^e-1) = 0 := by
    simp only [pow_add] at par ⊢
    linear_combination par
  have eq' := (mul_eq_zero.mp ((mul_eq_zero.mp eq).resolve_right (nz e he))).resolve_right (nz d hd)
  exact (pow_right_injective₀ (by norm_num : (0:ℤ)<10) (by norm_num : (10:ℤ)≠1)) (sub_eq_zero.mp eq')

/-- Count incidence pairs. At ordinary left vertices at most two indices
occur. A vertex with at least three uses the same offset globally; for each
time on that offset at most W words can meet the prescribed target arc. -/
theorem packet_bound {G T U : Type*} [DecidableEq G] [DecidableEq T]
    (edges : Finset U) (words : Finset G) (times : Finset T)
    (word : U → G) (time : U → T) (special : U → Prop) [DecidablePred special]
    (hw : ∀ e ∈ edges, word e ∈ words)
    (ht : ∀ e ∈ edges, time e ∈ times) (W : ℕ)
    (ordinary : ∀ a ∈ words, ((edges.filter (fun e => ¬special e)).filter
      (fun e => word e = a)).card ≤ 2)
    (onOffset : ∀ t ∈ times, ((edges.filter special).filter
      (fun e => time e = t)).card ≤ W) :
    edges.card ≤ 2*words.card + W*times.card := by
  have a := Finset.card_le_mul_card_image_of_maps_to
    (f := word) (s := edges.filter (fun e => ¬special e)) (t := words)
    (fun e he => hw e (Finset.mem_filter.mp he).1) 2 ordinary
  have b := Finset.card_le_mul_card_image_of_maps_to
    (f := time) (s := edges.filter special) (t := times)
    (fun e he => ht e (Finset.mem_filter.mp he).1) W onOffset
  rw [← Finset.filter_card_add_filter_neg_card_eq_card (s := edges) special]
  omega

end DecimalBlocks.WordTripleOrbit
