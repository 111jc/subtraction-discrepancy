import Std

/-!
# Payoff discrepancies in self-interest cumulative subtraction

Manuscript by 梁家聪. Lean 4.19.0, standard library only.
Payoff pairs are always ordered (mover, other player).
-/
namespace Subtraction

abbrev Pay := Nat × Nat

def takePay (s : Nat) (p : Pay) : Pay := (s + p.2, p.1)

def Legal (S : List Nat) (n s : Nat) : Prop := s ∈ S ∧ 0 < s ∧ s ≤ n

/-- Any sequence of legal moves ending with no legal move. -/
inductive Residue (S : List Nat) : Nat → Nat → Prop where
  | stop {n} (none : ∀ t, ¬ Legal S n t) : Residue S n n
  | step {n t r} (leg : Legal S n t) (rest : Residue S (n - t) r) : Residue S n r

/-- Backward induction with arbitrary choices among own-payoff maximizers.
    The continuation for each legal option is independently admissible. -/
inductive Outcome (S : List Nat) : Nat → Pay → Prop where
  | stop {n} (none : ∀ t, ¬ Legal S n t) : Outcome S n (0, 0)
  | play {n s} (leg : Legal S n s) (child : Nat → Pay)
      (sub : ∀ t, Legal S n t → Outcome S (n - t) (child t))
      (best : ∀ t, Legal S n t → t + (child t).2 ≤ s + (child s).2) :
      Outcome S n (takePay s (child s))

theorem total_residue {S n p} (hp : Outcome S n p) :
    ∃ r, Residue S n r ∧ p.1 + p.2 + r = n := by
  induction hp with
  | stop none => exact ⟨_, .stop none, by simp⟩
  | @play n s leg child sub best ih =>
    obtain ⟨r, hr, eq⟩ := ih s leg
    exact ⟨r, .step leg hr, by
      have hs := leg.2.2
      dsimp [takePay]
      omega⟩

/-- Alternating the chosen options of two backward-induction trees produces a
    legal terminal remainder below the corresponding crossed payoff sum plus residue. -/
theorem cross_residue {S n p q} (hp : Outcome S n p) (hq : Outcome S n q) :
    ∃ r, Residue S n r ∧ n ≤ p.1 + q.2 + r := by
  induction n using Nat.strongRecOn generalizing p q with
  | ind n ih =>
    cases hp with
    | stop none => exact ⟨n, .stop none, by omega⟩
    | @play _ s hs v sv bv =>
      cases hq with
      | stop none => exact False.elim (none s hs)
      | @play _ t ht w sw bw =>
        have htpos := ht.2.1
        have htfit := ht.2.2
        obtain ⟨r, hr, hk⟩ := ih (n - t) (by omega) (sw t ht) (sv t ht)
        have opt := bv t ht
        exact ⟨r, .step ht hr, by dsimp [takePay]; omega⟩

def gap (x y : Nat) := max (x - y) (y - x)
def distance (p q : Pay) := max (gap p.1 q.1) (gap p.2 q.2)

/-- A bound local to the particular starting heap, valid for arbitrary optimal tie choices. -/
theorem range_bound {S n p q lo hi} (hp : Outcome S n p) (hq : Outcome S n q)
    (bounds : ∀ r, Residue S n r → lo ≤ r ∧ r ≤ hi) :
    distance p q ≤ hi - lo := by
  obtain ⟨u, hu, eu⟩ := total_residue hp
  obtain ⟨v, hv, ev⟩ := total_residue hq
  obtain ⟨x, hx, ex⟩ := cross_residue hp hq
  obtain ⟨y, hy, ey⟩ := cross_residue hq hp
  have hu' := (bounds u hu).1
  have hv' := (bounds v hv).1
  have hx' := (bounds x hx).2
  have hy' := (bounds y hy).2
  simp only [distance, gap, Nat.max_le]
  omega

theorem residue_lt {S n r m} (hr : Residue S n r) (hm : m ∈ S) (pos : 0 < m) :
    r < m := by
  induction hr with
  | stop none => exact Nat.lt_of_not_ge (fun h => none m ⟨hm, pos, h⟩)
  | step _ _ ih => exact ih

private theorem residue_removed {S n r d} (hr : Residue S n r) (hd : ∀ s ∈ S, d ∣ s) :
    r ≤ n ∧ d ∣ n-r := by
  induction hr with
  | stop _ => simp
  | @step n t r ht _ ih =>
    have fit := ht.2.2
    obtain ⟨le, div⟩ := ih
    have eq : n-r = t+((n-t)-r) := by omega
    exact ⟨by omega, eq ▸ Nat.dvd_add (hd t ht.1) div⟩

theorem residue_width {S n lo hi m d} (hl : Residue S n lo) (hh : Residue S n hi)
    (hm : m ∈ S) (pos : 0 < m) (hd : ∀ s ∈ S, d ∣ s) : hi-lo ≤ m-d := by
  obtain ⟨l, dl⟩ := residue_removed hl hd
  obtain ⟨h, dh⟩ := residue_removed hh hd
  have eq : (n-lo)-(n-hi) = hi-lo := by omega
  have dd := Nat.dvd_sub dl dh
  rw [eq] at dd
  have small := residue_lt hh hm pos
  have low := Nat.le_of_dvd (by omega : 0 < m-(hi-lo)) (Nat.dvd_sub (hd m hm) dd)
  omega

theorem uniform_bound {S n p q m} (hp : Outcome S n p) (hq : Outcome S n q)
    (hm : m ∈ S) (pos : 0 < m) : distance p q ≤ m - 1 :=
  range_bound (lo := 0) (hi := m - 1) hp hq fun r hr =>
    ⟨Nat.zero_le r, by have := residue_lt hr hm pos; omega⟩

theorem scores_divisible {S n p d} (hp : Outcome S n p)
    (hd : ∀ s ∈ S, d ∣ s) : d ∣ p.1 ∧ d ∣ p.2 := by
  induction hp with
  | stop _ => exact ⟨Nat.dvd_zero _, Nat.dvd_zero _⟩
  | @play n s hs v _ _ ih =>
    obtain ⟨h1, h2⟩ := ih s hs
    exact ⟨Nat.dvd_add (hd s hs.1) h2, h1⟩

private theorem dvd_max {d x y : Nat} (hx : d ∣ x) (hy : d ∣ y) : d ∣ max x y := by
  by_cases h : x ≤ y
  · simpa [Nat.max_eq_right h] using hy
  · simpa [Nat.max_eq_left (by omega : y ≤ x)] using hx

private theorem dvd_gap {d x y : Nat} (hx : d ∣ x) (hy : d ∣ y) : d ∣ gap x y :=
  dvd_max (Nat.dvd_sub hx hy) (Nat.dvd_sub hy hx)

/-- Taking d to be the gcd gives the lattice refinement. -/
theorem lattice_bound {S n p q m d} (hp : Outcome S n p) (hq : Outcome S n q)
    (hm : m ∈ S) (pos : 0 < m) (hd : ∀ s ∈ S, d ∣ s) :
    distance p q ≤ m - d := by
  have small := uniform_bound hp hq hm pos
  obtain ⟨hp1, hp2⟩ := scores_divisible hp hd
  obtain ⟨hq1, hq2⟩ := scores_divisible hq hd
  have hdist : d ∣ distance p q := dvd_max (dvd_gap hp1 hq1) (dvd_gap hp2 hq2)
  have hm' := Nat.dvd_sub (hd m hm) hdist
  have lower := Nat.le_of_dvd (by omega : 0 < m - distance p q) hm'
  omega

theorem unique_of_min_divides {S n p q m} (hp : Outcome S n p) (hq : Outcome S n q)
    (hm : m ∈ S) (pos : 0 < m) (hd : ∀ s ∈ S, m ∣ s) : p = q := by
  have eq := lattice_bound hp hq hm pos hd
  simp only [distance, gap, Nat.max_le, Nat.sub_self] at eq
  exact Prod.ext (by omega) (by omega)

/-- true means friendly, false means antagonistic. -/
def better (friendly : Bool) (p q : Pay) : Pay :=
  if p.1 > q.1 then p else if p.1 < q.1 then q
  else if friendly then (if p.2 ≥ q.2 then p else q)
  else (if p.2 ≤ q.2 then p else q)

def pick (friendly : Bool) (candidates : List Pay) : Pay :=
  candidates.foldr (better friendly) (0, 0)

def evaluate (S : List Nat) (f g : Bool) (n : Nat) : Pay :=
  pick f (S.map fun s =>
    if _valid : 0 < s ∧ s ≤ n then takePay s (evaluate S g f (n - s)) else (0, 0))
termination_by n
decreasing_by omega

private theorem better_mem (f : Bool) (p q : Pay) :
    better f p q = p ∨ better f p q = q := by
  by_cases h : p.1 > q.1
  · simp [better, h]
  by_cases k : p.1 < q.1
  · simp [better, h, k]
  cases f <;> by_cases m : p.2 ≤ q.2 <;> by_cases n : q.2 ≤ p.2 <;> simp [better, h, k, m, n]

private theorem better_fst (f : Bool) (p q : Pay) :
    (better f p q).1 = max p.1 q.1 := by
  by_cases h : p.1 > q.1
  · simp [better, h, Nat.max_eq_left (by omega : q.1 ≤ p.1)]
  by_cases k : p.1 < q.1
  · simp [better, h, k, Nat.max_eq_right (by omega : p.1 ≤ q.1)]
  rcases better_mem f p q with e | e <;> rw [e] <;> omega

private theorem pick_mem (f : Bool) (l : List Pay) :
    pick f l = (0, 0) ∨ pick f l ∈ l := by
  induction l with
  | nil => exact .inl rfl
  | cons x xs ih =>
    change better f x (pick f xs) = _ ∨ better f x (pick f xs) ∈ x :: xs
    rcases better_mem f x (pick f xs) with h | h
    · rw [h]
      exact .inr (List.Mem.head _)
    · rw [h]
      exact ih.imp_right (List.Mem.tail x)

private theorem pick_fst (f : Bool) {l : List Pay} {x : Pay} (h : x ∈ l) :
    x.1 ≤ (pick f l).1 := by
  induction l with
  | nil => cases h
  | cons y ys ih =>
    change x.1 ≤ (better f y (pick f ys)).1
    rw [better_fst]
    rcases List.mem_cons.mp h with e | e
    · exact e ▸ Nat.le_max_left _ _
    · exact Nat.le_trans (ih e) (Nat.le_max_right _ _)

/-- The executable recurrence realizes an Outcome for each of the four conventions. -/
theorem evaluate_outcome (S : List Nat) (f g : Bool) (n : Nat) :
    Outcome S n (evaluate S f g n) := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    rw [evaluate]
    let w := fun s => if _ : 0 < s ∧ s ≤ n then
      takePay s (evaluate S g f (n - s)) else (0, 0)
    change Outcome S n (pick f (S.map w))
    have maximal (t : Nat) (ht : Legal S n t) :
        t + (evaluate S g f (n - t)).2 ≤ (pick f (S.map w)).1 := by
      have hmem : w t ∈ S.map w := List.mem_map.mpr ⟨t, ht.1, rfl⟩
      simpa [w, ht.2, takePay] using pick_fst f hmem
    have zeroCase (hz : pick f (S.map w) = (0, 0)) : Outcome S n (pick f (S.map w)) := by
      rw [hz]
      apply Outcome.stop
      intro t ht
      have h := maximal t ht
      rw [hz] at h
      have hpos := ht.2.1
      dsimp at h
      omega
    rcases pick_mem f (S.map w) with hz | hmem
    · exact zeroCase hz
    · obtain ⟨s, hs, he⟩ := List.mem_map.mp hmem
      by_cases ok : 0 < s ∧ s ≤ n
      · have eq : pick f (S.map w) = takePay s (evaluate S g f (n - s)) := by
          simpa [w, ok] using he.symm
        rw [eq]
        apply Outcome.play ⟨hs, ok⟩ (fun t => evaluate S g f (n - t))
        · intro t ht
          have := ht.2.1
          have := ht.2.2
          exact ih _ (by omega) _ _
        · intro t ht
          simpa [eq, takePay] using maximal t ht
      · exact zeroCase (by simpa [w, ok] using he.symm)

end Subtraction
