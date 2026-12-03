import DecimalBlocks.Branching

namespace DecimalBlocks

/-- A finite path, retaining the decimal label of each edge. -/
inductive IntervalWalk {s : ℕ} (E : Fin s → ℕ → Fin s → Prop) : Fin s → Fin s → Type where
  | nil (u : Fin s) : IntervalWalk E u u
  | cons {u v z d} (edge : E u d v) (tail : IntervalWalk E v z) : IntervalWalk E u z

namespace IntervalWalk

variable {s : ℕ} {E : Fin s → ℕ → Fin s → Prop} {u v z : Fin s}

def len : {u v : Fin s} → IntervalWalk E u v → ℕ
  | _, _, .nil _ => 0
  | _, _, .cons _ w => 1 + len w

noncomputable def pull : {u v : Fin s} → IntervalWalk E u v → ℝ → ℝ
  | _, _, .nil _ => id
  | _, _, .cons (d := d) _ w => fun x => ((d : ℝ) + pull w x) / 10

def append : {u v : Fin s} → IntervalWalk E u v → IntervalWalk E v z → IntervalWalk E u z
  | _, _, .nil _, q => q
  | _, _, .cons e w, q => .cons e (append w q)

theorem pull_append (p : IntervalWalk E u v) (q : IntervalWalk E v z) (x : ℝ) :
    (p.append q).pull x = p.pull (q.pull x) := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [append, pull, ih]

theorem len_append (p : IntervalWalk E u v) (q : IntervalWalk E v z) :
    (p.append q).len = p.len + q.len := by
  induction p with
  | nil => simp [append, len]
  | cons _ _ ih => simp only [append, len, ih, Nat.add_assoc]

theorem increasing (p : IntervalWalk E u v) : StrictMono p.pull := by
  induction p with
  | nil => exact strictMono_id
  | cons e w ih =>
    intro a b hab
    exact div_lt_div_of_pos_right (add_lt_add_left (ih hab) _) (by norm_num)

theorem continuous_pull (p : IntervalWalk E u v) : Continuous p.pull := by
  induction p with
  | nil => exact continuous_id
  | cons e w ih => exact (continuous_const.add ih).div_const _

end IntervalWalk

/-- Finite interval data: inverse coverage is checked by two endpoint
inequalities, and actual avoidance on a cell only concerns its irrational interior. -/
structure MarkovCells {s : ℕ} (E : Fin s → ℕ → Fin s → Prop) (k v M : ℕ) where
  lo : Fin s → ℝ
  hi : Fin s → ℝ
  pos : ∀ i, lo i < hi i
  left : ∀ i, 0 ≤ lo i
  right : ∀ i, hi i ≤ 1
  edge : ∀ {i j d}, E i d j →
    lo i ≤ ((d : ℝ) + lo j)/10 ∧ ((d : ℝ) + hi j)/10 ≤ hi i
  safe : ∀ i y, y ∈ Set.Ioo (lo i) (hi i) → Irrational y → missesWord k v M y

namespace MarkovCells

variable {s k v M : ℕ} {E : Fin s → ℕ → Fin s → Prop}

theorem bounds (D : MarkovCells E k v M) {u j : Fin s} (p : IntervalWalk E u j) :
    D.lo u ≤ p.pull (D.lo j) ∧ p.pull (D.hi j) ≤ D.hi u := by
  induction p with
  | nil => exact ⟨le_rfl,le_rfl⟩
  | cons e w ih =>
    have h := D.edge e
    exact ⟨h.1.trans (div_le_div_of_nonneg_right (add_le_add_left ih.1 _) (by norm_num)),
      (div_le_div_of_nonneg_right (add_le_add_left ih.2 _) (by norm_num)).trans h.2⟩

theorem interior (D : MarkovCells E k v M) {u j : Fin s} (p : IntervalWalk E u j)
    {y : ℝ} (hy : y ∈ Set.Ioo (D.lo j) (D.hi j)) :
    p.pull y ∈ Set.Ioo (D.lo u) (D.hi u) :=
  ⟨lt_of_le_of_lt (D.bounds p).1 (p.increasing hy.1),
   lt_of_lt_of_le (p.increasing hy.2) (D.bounds p).2⟩

private theorem unitCell (D : MarkovCells E k v M) {u : Fin s} {y : ℝ}
    (hy : y ∈ Set.Ioo (D.lo u) (D.hi u)) : y ∈ Set.Ico 0 1 :=
  ⟨(D.left u).trans hy.1.le, lt_of_lt_of_le hy.2 (D.right u)⟩

private theorem tail_prepend (d : ℕ) {y : ℝ} (hy : y ∈ Set.Ico 0 1) :
    decimalTail (((d : ℝ)+y)/10) 1 = y := by
  unfold decimalTail
  rw [pow_one, show (10 : ℝ) * (((d : ℝ)+y)/10) = y+d by ring,
    Int.fract_add_natCast, Int.fract_eq_self.mpr hy]

theorem return_tail (D : MarkovCells E k v M) {u j : Fin s} (p : IntervalWalk E u j)
    {y : ℝ} (hy : y ∈ Set.Ioo (D.lo j) (D.hi j)) :
    decimalTail (p.pull y) p.len = y := by
  induction p with
  | nil => simpa [IntervalWalk.len, IntervalWalk.pull, decimalTail] using
      Int.fract_eq_self.mpr (D.unitCell hy)
  | cons e w ih =>
    rw [IntervalWalk.len, decimalTail_add, IntervalWalk.pull, tail_prepend _ (D.unitCell (D.interior w hy))]
    exact ih hy

theorem safe_along (D : MarkovCells E k v M) {u j : Fin s} (p : IntervalWalk E u j)
    {y : ℝ} (hy : y ∈ Set.Ioo (D.lo j) (D.hi j)) (hx : Irrational (p.pull y)) :
    ∀ n < p.len, missesWord k v M (decimalTail (p.pull y) n) := by
  induction p with
  | nil => intro n hn; simp [IntervalWalk.len] at hn
  | @cons u j z d e w ih =>
    intro n hn
    have hwy := D.interior w hy
    have hs : decimalTail ((IntervalWalk.cons e w).pull y) 1 = w.pull y :=
      tail_prepend d (D.unitCell hwy)
    cases n with
    | zero =>
      have hy' := D.interior (.cons e w) hy
      simpa [decimalTail, Int.fract_eq_self.mpr (D.unitCell hy')] using D.safe u _ hy' hx
    | succ n =>
      have hwi : Irrational (w.pull y) := hs ▸ decimalTail_irrational hx 1
      have hlt : n < w.len := by change n+1 < 1+w.len at hn; omega
      rw [show n+1=1+n by omega, decimalTail_add, hs]
      exact ih hy hwi n hlt

end MarkovCells

/-- Two first edges with ordered (possibly touching) closed inverse images, and
a return path after each first edge, produce an actual irrational avoiding the word.
No disjointness or compact domain for the composed returns is assumed. -/
theorem irrational_avoider_of_branching_interval_walks
    {s k v M : ℕ} {E : Fin s → ℕ → Fin s → Prop} (D : MarkovCells E k v M)
    {u j0 j1 : Fin s} {d0 d1 : ℕ}
    (e0 : E u d0 j0) (e1 : E u d1 j1)
    (p0 : IntervalWalk E j0 u) (p1 : IntervalWalk E j1 u)
    (order : (d0 : ℝ) + D.hi j0 ≤ (d1 : ℝ) + D.lo j1) :
    ∃ x ∈ Set.Ioo (D.lo u) (D.hi u), Irrational x ∧ ∀ m : ℕ, 1 ≤ m → m ≤ M →
      ∀ n, radixBlock 10 n k ((m : ℝ)*x) ≠ (v : ℤ) := by
  let w0 := IntervalWalk.cons e0 p0
  let w1 := IntervalWalk.cons e1 p1
  let f := w0.pull
  let g := w1.pull
  let l := D.lo u
  let r := D.hi u
  have hlr : l < r := D.pos _
  have F : StrictMono f := w0.increasing
  have G : StrictMono g := w1.increasing
  have hf : l ≤ f l ∧ f r ≤ r := D.bounds w0
  have hg : l ≤ g l ∧ g r ≤ r := D.bounds w1
  have sep : f r ≤ g l := by
    change ((d0 : ℝ) + p0.pull (D.hi u))/10 ≤ ((d1 : ℝ) + p1.pull (D.lo u))/10
    exact div_le_div_of_nonneg_right (by linarith only [order, (D.bounds p0).2,
      (D.bounds p1).1]) (by norm_num)
  have hgl : l < g l := (lt_of_le_of_lt hf.1 (F hlr)).trans_le sep
  have hfr : f r < r := lt_of_le_of_lt sep ((G hlr).trans_le hg.2)
  let a := f (g l)
  let b := g (f r)
  have hla : l < a := lt_of_le_of_lt hf.1 (F hgl)
  have hbr : b < r := (G hfr).trans_le hg.2
  have haf : a < f r := F ((G hlr).trans_le hg.2)
  have hgb : g l < b := G (lt_of_le_of_lt hf.1 (F hlr))
  have hab : a < b := (haf.trans_le sep).trans hgb
  let J := Set.Icc a b
  have openCell {z : ℝ} (hz : z ∈ J) : z ∈ Set.Ioo (D.lo u) (D.hi u) :=
    ⟨hla.trans_le hz.1, lt_of_le_of_lt hz.2 hbr⟩
  let path (c : Bool) := if c then w1.append w0 else w0.append w1
  have h0 (z : ℝ) : (path false).pull z = f (g z) := w0.pull_append w1 z
  have h1 (z : ℝ) : (path true).pull z = g (f z) := w1.pull_append w0 z
  obtain ⟨x,hx,hirr,avoids⟩ := irrational_avoider_of_two_return_lengths k v M
    (fun c => (path c).len)
    (by intro c; cases c <;> simp [path, w0, w1, IntervalWalk.len_append, IntervalWalk.len])
    J ⟨a, le_rfl, hab.le⟩ isCompact_Icc (fun z hz => D.unitCell (openCell hz))
    (fun c => (path c).pull)
    (by
      intro c z hz
      have zl : l ≤ z := (openCell hz).1.le
      have zr : z ≤ r := (openCell hz).2.le
      cases c
      · change (path false).pull z ∈ J
        rw [h0]
        exact ⟨F.monotone (G.monotone zl),
          (F.monotone ((G.monotone zr).trans hg.2)).trans (sep.trans hgb.le)⟩
      · change (path true).pull z ∈ J
        rw [h1]
        exact ⟨(haf.le.trans sep).trans (G.monotone (hf.1.trans (F.monotone zl))),
          G.monotone (F.monotone zr)⟩)
    (fun c => (path c).continuous_pull.continuousOn)
    (by
      intro z hz z' hz'
      change (path false).pull z ≠ (path true).pull z'
      rw [h0, h1]
      apply ne_of_lt
      exact (F ((G (openCell hz).2).trans_le hg.2)).trans_le
        (sep.trans (G.monotone (hf.1.trans (F.monotone (openCell hz').1.le)))))
    (fun c z hz => D.return_tail (path c) (openCell hz))
    (fun c z hz hzi => D.safe_along (path c) (openCell hz) hzi)
  exact ⟨x,openCell hx,hirr,avoids⟩

end DecimalBlocks
