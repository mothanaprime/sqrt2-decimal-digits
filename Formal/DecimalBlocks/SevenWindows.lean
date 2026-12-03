import DecimalBlocks.WindowArithmetic

namespace DecimalBlocks.Seven

open WindowArithmetic

abbrev Forces := WindowArithmetic.Forces 7

private def r0 : Ranges := [(0,199),(1657,1676),(2000,2030),(3272,3342),
  (4000,4029),(4941,5057),(6000,6032),(6606,6676),(8000,8031),(8322,8343),(9942,9999)]
private def r1 : Ranges := [(0,19),(165,167),(1660,1667),(3327,3334),(6660,6667),(9994,9999)]
private def r2 : Ranges := [(0,1),(16,16),(166,166),(1666,1666),(3332,3333),(6666,6666),(9999,9999)]
private def r3 : Ranges := [(0,1),(16,16),(166,166),(1666,1666),(3333,3333),(6666,6666),(9999,9999)]
def core := inside r3

/-- Each pair is an exclusive endpoint and a witness multiplier on that interval.
A zero multiplier designates an exceptional interval. All claimed coverage is checked below. -/
private def coverTable : List (Nat × Nat) :=
  [(200,0), (228,35), (258,31), (285,28), (320,25), (363,22), (400,20),
    (444,18), (500,16), (571,14), (615,13), (666,12), (727,11), (800,10),
    (888,9), (1000,8), (1142,7), (1200,15), (1333,6), (1384,13), (1411,34),
    (1600,5), (1647,17), (1657,35), (1677,0), (1705,34), (1800,10), (2000,4),
    (2031,0), (2060,33), (2111,18), (2153,13), (2250,8), (2333,12), (2375,16),
    (2666,3), (2714,14), (2800,10), (2833,24), (2838,31), (3000,6), (3111,9),
    (3166,12), (3200,15), (3238,21), (3266,30), (3272,33), (3343,0), (3371,35),
    (3454,11), (3600,5), (4000,2), (4030,0), (4058,34), (4105,19), (4142,14),
    (4222,9), (4260,23), (4500,4), (4666,6), (4750,8), (4833,12), (4875,16),
    (4916,24), (4941,34), (5058,0), (5085,35), (5120,25), (5176,17), (5230,13),
    (5333,9), (5428,7), (5600,5), (5666,12), (5692,26), (6000,3), (6033,0),
    (6064,31), (6125,16), (6181,11), (6333,6), (6357,28), (6444,9), (6500,12),
    (6555,18), (6583,24), (6606,33), (6677,0), (6705,34), (6800,10), (7000,4),
    (8000,1), (8032,0), (8062,32), (8117,17), (8166,12), (8285,7), (8320,25),
    (8322,31), (8344,0), (8375,32), (8500,8), (9000,2), (9333,3), (9500,4),
    (9666,6), (9750,8), (9833,12), (9882,17), (9920,25), (9942,35), (10000,0)]

private theorem first {t : Nat} (ht : t < 10000)
    (h : ∀ m, 1 ≤ m → m ≤ 35 → ¬Forces t m) : inside r0 t = true := by
  rcases cover_sound (r0:=r0) (d:=7) (M:=35) (a:=0) coverTable (by decide +kernel) (Nat.zero_le t) ht with hp | ⟨m,hm,hm',hf⟩
  · exact hp
  · exact False.elim (h m hm hm' hf)

set_option maxHeartbeats 0 in
private theorem prune0 {a b c : Nat} (ab : a%1000 = b/10) (bc : b%1000 = c/10)
    (ha : inside r0 a = true) (hb : inside r0 b = true) (hc : inside r0 c = true) :
    inside r1 b = true := by
  simp [inside, r0, r1] at ha hb hc ⊢
  omega

set_option maxHeartbeats 0 in
private theorem prune1 {a b c : Nat} (ab : a%1000 = b/10) (bc : b%1000 = c/10)
    (_ha : inside r1 a = true) (hb : inside r1 b = true) (hc : inside r1 c = true) :
    inside r2 b = true := by
  simp [inside, r1, r2] at _ha hb hc ⊢
  omega

set_option maxHeartbeats 0 in
private theorem prune2 {a b c : Nat} (ab : a%1000 = b/10) (bc : b%1000 = c/10)
    (_ha : inside r2 a = true) (hb : inside r2 b = true) (hc : inside r2 c = true) :
    inside r3 b = true := by
  simp [inside, r2, r3] at _ha hb hc ⊢
  omega

/-- Every sufficiently late window of a missed tail belongs to the eight-window core. -/
theorem core_of_avoiding (w : Nat → Nat) (bound : ∀ n, w n < 10000)
    (overlap : ∀ n, w n % 1000 = w (n+1) / 10)
    (avoid : ∀ n m, 1 ≤ m → m ≤ 35 → ¬Forces (w n) m) :
    ∀ n, core (w (n+3)) = true := by
  have h0 (n : Nat) := first (bound n) (avoid n)
  have h1 (n : Nat) : inside r1 (w (n+1)) = true :=
    prune0 (overlap n) (overlap (n+1)) (h0 n) (h0 (n+1)) (h0 (n+2))
  have h2 (n : Nat) : inside r2 (w (n+2)) = true :=
    prune1 (overlap (n+1)) (overlap (n+2)) (h1 n) (h1 (n+1)) (h1 (n+2))
  exact fun n =>
    prune2 (overlap (n+2)) (overlap (n+3)) (h2 n) (h2 (n+1)) (h2 (n+2))

private theorem core_order {a b : Nat} (ha : core a = true) (hb : core b = true)
    (edge : a%1000 = b/10) : a ≤ b := by
  simp [core, inside, r3] at ha hb
  omega

private theorem stabilizes (w : Nat → Nat) (stepUp : ∀ n, w n ≤ w (n+1))
    (B : Nat) (cap : ∀ n, w n ≤ B) : ∃ t, ∀ j, w (t+j) = w t := by
  induction B with
  | zero => exact ⟨0, fun j => by have := cap j; have := cap 0; simp; omega⟩
  | succ B ih =>
    by_cases h : ∃ n, w n = B+1
    · obtain ⟨n, hn⟩ := h
      refine ⟨n, fun j => ?_⟩
      induction j with
      | zero => rfl
      | succ j hj =>
        change w (n+j+1) = w n
        have := stepUp (n+j)
        have := cap (n+j+1)
        omega
    · apply ih
      intro n
      have := cap n
      have hn : w n ≠ B+1 := fun e => h ⟨n,e⟩
      omega

/-- An infinite path of windows avoiding all 35 witnesses has a constant tail. -/
theorem constant_of_avoiding (w : Nat → Nat) (bound : ∀ n, w n < 10000)
    (overlap : ∀ n, w n % 1000 = w (n+1) / 10)
    (avoid : ∀ n m, 1 ≤ m → m ≤ 35 → ¬Forces (w n) m) :
    ∃ t, ∀ j, w (t+j) = w t := by
  have hc := core_of_avoiding w bound overlap avoid
  let v := fun n => w (n+3)
  have up (n : Nat) : v n ≤ v (n+1) :=
    core_order (hc n) (hc (n+1)) (overlap (n+3))
  obtain ⟨t, ht⟩ := stabilizes v up 10000 (fun n => Nat.le_of_lt (bound (n+3)))
  exact ⟨t+3, fun j => by simpa [v, Nat.add_right_comm] using ht j⟩

end DecimalBlocks.Seven
