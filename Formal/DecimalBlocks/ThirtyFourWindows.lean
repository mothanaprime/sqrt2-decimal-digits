import DecimalBlocks.WindowArithmetic

namespace DecimalBlocks.ThirtyFour

open WindowArithmetic

/-- Four-digit window intervals not forced by the covering table below. -/
private def r0 : Ranges := [
  (0,205), (1655,1676), (2000,2030), (3272,3343), (4000,4029), (4941,5060), (6000,6032),
  (6606,6676), (8000,8031), (8322,8343), (9941,9999)]
private def r1 : Ranges := [
  (0,20), (165,167), (200,203), (1660,1667), (2000,2020), (3327,3334), (6660,6667),
  (9994,9999)]
private def r2 : Ranges := [
  (0,2), (16,16), (20,20), (166,166), (200,202), (1666,1666), (2000,2002),
  (2016,2016), (2020,2020), (3332,3333), (6666,6666), (9999,9999)]
private def r3 : Ranges := [
  (0,2), (16,16), (20,20), (166,166), (200,202), (1666,1666), (2000,2002),
  (2016,2016), (2020,2020), (3333,3333), (6666,6666), (9999,9999)]

private def coverTable : Ranges := [
  (206,0), (235,34), (266,30), (296,27), (333,24), (363,22), (400,20),
  (444,18), (500,16), (571,14), (615,13), (666,12), (727,11), (800,10),
  (888,9), (1000,8), (1142,7), (1200,15), (1333,6), (1384,13), (1411,34),
  (1600,5), (1647,17), (1655,29), (1677,0), (1705,34), (1800,10), (2000,4),
  (2031,0), (2060,33), (2111,18), (2153,13), (2250,8), (2333,12), (2375,16),
  (2666,3), (2714,14), (2800,10), (2833,24), (2838,31), (3000,6), (3111,9),
  (3166,12), (3200,15), (3238,21), (3266,30), (3272,33), (3344,0), (3375,32),
  (3500,8), (4000,2), (4030,0), (4058,34), (4105,19), (4142,14), (4222,9),
  (4260,23), (4500,4), (4666,6), (4750,8), (4833,12), (4875,16), (4916,24),
  (4941,34), (5061,0), (5090,33), (5130,23), (5176,17), (5230,13), (5333,9),
  (5428,7), (5600,5), (5666,12), (5692,26), (6000,3), (6033,0), (6064,31),
  (6125,16), (6181,11), (6333,6), (6357,28), (6444,9), (6500,12), (6555,18),
  (6583,24), (6606,33), (6677,0), (6705,34), (6800,10), (7000,4), (8000,1),
  (8032,0), (8062,32), (8117,17), (8166,12), (8285,7), (8320,25), (8322,31),
  (8344,0), (8375,32), (8500,8), (9000,2), (9333,3), (9500,4), (9666,6),
  (9750,8), (9833,12), (9882,17), (9920,25), (9941,34), (10000,0)]

private theorem first {t : Nat} (ht : t < 10000)
    (h : ∀ m, 1 ≤ m → m ≤ 34 → ¬Forces 7 t m) : inside r0 t = true := by
  rcases cover_sound (r0:=r0) (d:=7) (M:=34) (a:=0) coverTable (by decide +kernel) (Nat.zero_le t) ht with hp | ⟨m,hm,hm',hf⟩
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

/-- Every sufficiently late window of a missed tail belongs to the eighteen-window core. -/
private theorem core_of_avoiding (w : Nat → Nat) (bound : ∀ n, w n < 10000)
    (overlap : ∀ n, w n % 1000 = w (n+1) / 10)
    (avoid : ∀ n m, 1 ≤ m → m ≤ 34 → ¬Forces 7 (w n) m) :
    ∀ n, inside r3 (w (n+3)) = true := by
  have h0 (n : Nat) := first (bound n) (avoid n)
  have h1 (n : Nat) : inside r1 (w (n+1)) = true :=
    prune0 (overlap n) (overlap (n+1)) (h0 n) (h0 (n+1)) (h0 (n+2))
  have h2 (n : Nat) : inside r2 (w (n+2)) = true :=
    prune1 (overlap (n+1)) (overlap (n+2)) (h1 n) (h1 (n+1)) (h1 (n+2))
  exact fun n =>
    prune2 (overlap (n+2)) (overlap (n+3)) (h2 n) (h2 (n+1)) (h2 (n+2))


private def trap (a : Nat) : Prop := a=3333 ∨ a=6666 ∨ a=9999

private theorem trap_loop {a b : Nat} (ha : trap a) (hb : inside r3 b = true)
    (edge : a%1000=b/10) : b=a := by
  simp [trap] at ha
  simp [inside,r3] at hb
  omega

private def s0 : Ranges := [
  (0,2), (16,16), (20,20), (166,166), (200,202), (1666,1666), (2000,2002),
  (2016,2016), (2020,2020)]
private def s1 : Ranges := [
  (0,2), (16,16), (20,20), (166,166), (200,202), (2000,2002), (2016,2016),
  (2020,2020)]
private def s2 : Ranges := [
  (0,2), (16,16), (20,20), (200,202), (2000,2002), (2016,2016), (2020,2020)]
private def s3 : Ranges := [
  (0,2), (20,20), (200,202), (2000,2002), (2020,2020)]
def safeWindows : Ranges := [
  (0,0), (2,2), (20,20), (200,200), (202,202), (2000,2000), (2002,2002),
  (2020,2020)]

private theorem outside_trap {a : Nat} (h : inside r3 a=true) (ht : ¬trap a) :
    inside s0 a=true := by
  simp [inside,r3] at h
  simp [trap] at ht
  simp [inside,s0]
  omega

private theorem refine0 {a b : Nat} (ha : inside s0 a=true) (hb : inside s0 b=true)
    (edge : a%1000=b/10) : inside s1 a=true := by
  simp [inside,s0] at ha hb
  simp [inside,s1]
  omega

private theorem refine1 {a b : Nat} (ha : inside s1 a=true) (hb : inside s1 b=true)
    (edge : a%1000=b/10) : inside s2 a=true := by
  simp [inside,s1] at ha hb
  simp [inside,s2]
  omega

private theorem refine2 {a b : Nat} (ha : inside s2 a=true) (hb : inside s2 b=true)
    (edge : a%1000=b/10) : inside s3 a=true := by
  simp [inside,s2] at ha hb
  simp [inside,s3]
  omega

private theorem refine3 {a b : Nat} (ha : inside s3 a=true) (hb : inside s3 b=true)
    (edge : a%1000=b/10) : inside safeWindows a=true := by
  simp [inside,s3] at ha hb
  simp [inside,safeWindows]
  omega

/-- A path of windows for which none of the 34 multipliers forces seven either
enters a constant loop or has only legal isolated-two windows after three steps. -/
theorem graph_dichotomy (w : Nat → Nat) (bound : ∀ n, w n < 10000)
    (overlap : ∀ n, w n % 1000 = w (n+1)/10)
    (avoid : ∀ n m, 1 ≤ m → m ≤ 34 → ¬Forces 7 (w n) m) :
    (∃ t, ∀ j, w (t+j) = w t) ∨ (∀ j, inside safeWindows (w (j+3)) = true) := by
  have core := core_of_avoiding w bound overlap avoid
  by_cases trapped : ∃ i, trap (w (i+3))
  · obtain ⟨i, hi⟩ := trapped
    left
    refine ⟨i+3,?_⟩
    intro j
    induction j with
    | zero => rfl
    | succ j ih =>
      have ht : trap (w ((i+3)+j)) := ih ▸ hi
      have hc : inside r3 (w ((i+3)+j+1))=true := by
        simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using core (i+j+1)
      exact (trap_loop ht hc (overlap _)).trans ih
  · right
    have h0 (j : Nat) := outside_trap (core j) (fun h => trapped ⟨j,h⟩)
    have h1 (j : Nat) := refine0 (h0 j) (h0 (j+1)) (overlap (j+3))
    have h2 (j : Nat) := refine1 (h1 j) (h1 (j+1)) (overlap (j+3))
    have h3 (j : Nat) := refine2 (h2 j) (h2 (j+1)) (overlap (j+3))
    exact fun j => refine3 (h3 j) (h3 (j+1)) (overlap (j+3))

end DecimalBlocks.ThirtyFour
