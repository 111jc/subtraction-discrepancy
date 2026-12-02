import Scoring

/-!
Finite restriction of the full game tree. This file compares a game specified
by an arbitrary predicate on positive moves with the list-based formalization.
-/
namespace Subtraction

def SetLegal (A : Nat → Prop) (n t : Nat) : Prop := A t ∧ 0 < t ∧ t ≤ n

inductive SetOutcome (A : Nat → Prop) : Nat → Pay → Prop where
  | stop {n} (none : ∀ t, ¬ SetLegal A n t) : SetOutcome A n (0, 0)
  | play {n s} (leg : SetLegal A n s) (child : Nat → Pay)
      (sub : ∀ t, SetLegal A n t → SetOutcome A (n - t) (child t))
      (best : ∀ t, SetLegal A n t → t + (child t).2 ≤ s + (child s).2) :
      SetOutcome A n (takePay s (child s))

/-- List every positive permitted move up to T. No decidability of A is assumed. -/
noncomputable def restrictMoves (A : Nat → Prop) (T : Nat) : List Nat := by
  classical
  exact (List.range (T+1)).filter (fun t => decide (A t ∧ 0 < t))

private theorem mem_restrict {A T t} :
    t ∈ restrictMoves A T ↔ t ≤ T ∧ A t ∧ 0 < t := by
  classical
  simp [restrictMoves, Nat.lt_succ_iff]

private theorem same_moves {A T n t} (bound : n ≤ T) :
    SetLegal A n t ↔ Legal (restrictMoves A T) n t := by
  constructor
  · rintro ⟨valid, pos, fit⟩
    exact ⟨mem_restrict.mpr ⟨Nat.le_trans fit bound, valid, pos⟩, pos, fit⟩
  · rintro ⟨mem, pos, fit⟩
    exact ⟨(mem_restrict.mp mem).2.1, pos, fit⟩

/-- Holding T fixed preserves legal actions in every subgame below the root,
    even when a different maximizing continuation is selected at each history. -/
theorem finite_restriction {A T n p} (bound : n ≤ T) :
    SetOutcome A n p ↔ Outcome (restrictMoves A T) n p := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    constructor
    · intro h
      cases h with
      | stop none => exact .stop (fun t ht => none t ((same_moves bound).mpr ht))
      | play hs child sub best =>
        apply Outcome.play ((same_moves bound).mp hs) child
        · intro t ht
          have orig := (same_moves bound).mpr ht
          have pos := orig.2.1
          have fit := orig.2.2
          exact (ih (n-t) (by omega) (by omega)).mp (sub t orig)
        · exact fun t ht => best t ((same_moves bound).mpr ht)
    · intro h
      cases h with
      | stop none => exact .stop (fun t ht => none t ((same_moves bound).mp ht))
      | play hs child sub best =>
        apply SetOutcome.play ((same_moves bound).mpr hs) child
        · intro t ht
          have finite := (same_moves bound).mp ht
          have pos := ht.2.1
          have fit := ht.2.2
          exact (ih (n-t) (by omega) (by omega)).mpr (sub t finite)
        · exact fun t ht => best t ((same_moves bound).mp ht)

/-- In particular all four deterministic profiles give actual outcomes. -/
theorem set_evaluate_outcome (A : Nat → Prop) (f g : Bool) (n : Nat) :
    SetOutcome A n (evaluate (restrictMoves A n) f g n) :=
  (finite_restriction (Nat.le_refl n)).mpr (evaluate_outcome _ f g n)

/-- For any (even infinite) action set, any positive member m, and any common
    divisor d, all equilibrium payoff pairs are at distance at most m-d. -/
theorem any_set_bound {A n m d p q} (hm : A m) (pos : 0 < m)
    (div : ∀ s, A s → 0 < s → d ∣ s) (hp : SetOutcome A n p) (hq : SetOutcome A n q) :
    distance p q ≤ m-d := by
  let T := max n m
  have hn : n ≤ T := Nat.le_max_left _ _
  have mem : m ∈ restrictMoves A T := mem_restrict.mpr ⟨Nat.le_max_right _ _, hm, pos⟩
  apply lattice_bound ((finite_restriction hn).mp hp) ((finite_restriction hn).mp hq) mem pos
  intro s hs
  exact div s (mem_restrict.mp hs).2.1 (mem_restrict.mp hs).2.2

/-- Literal boundedness quantifiers, including an empty action set. -/
theorem conjecture17 (A : Nat → Prop) :
    ∃ B, ∀ n p q, SetOutcome A n p → SetOutcome A n q → distance p q ≤ B := by
  classical
  by_cases existsMove : ∃ m, A m ∧ 0 < m
  · obtain ⟨m, hm, pos⟩ := existsMove
    exact ⟨m-1, fun _ _ _ hp hq => any_set_bound hm pos (fun s _ _ => Nat.one_dvd s) hp hq⟩
  · have zero {n p} (h : SetOutcome A n p) : p = (0, 0) := by
      cases h with
      | stop _ => rfl
      | @play _ s leg _ _ _ => exact False.elim (existsMove ⟨s, leg.1, leg.2.1⟩)
    exact ⟨0, fun _ _ _ hp hq => by rw [zero hp, zero hq]; decide⟩

inductive SetResidue (A : Nat → Prop) : Nat → Nat → Prop where
  | stop {n} (none : ∀ t, ¬ SetLegal A n t) : SetResidue A n n
  | step {n t r} (legal : SetLegal A n t) (rest : SetResidue A (n-t) r) : SetResidue A n r

theorem finite_residues {A T n r} (bound : n ≤ T) :
    SetResidue A n r ↔ Residue (restrictMoves A T) n r := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    constructor
    · intro h
      cases h with
      | stop none => exact .stop (fun t ht => none t ((same_moves bound).mpr ht))
      | step legal rest =>
        have pos := legal.2.1
        have fit := legal.2.2
        exact .step ((same_moves bound).mp legal) ((ih _ (by omega) (by omega)).mp rest)
    · intro h
      cases h with
      | stop none => exact .stop (fun t ht => none t ((same_moves bound).mp ht))
      | step legal rest =>
        have pos := legal.2.1
        have fit := legal.2.2
        exact .step ((same_moves bound).mpr legal) ((ih _ (by omega) (by omega)).mpr rest)

private theorem score_cutoff {A : Nat → Prop} {n T U : Nat} (hT : n ≤ T) (hU : n ≤ U) :
    zeroScore (restrictMoves A T) n = zeroScore (restrictMoves A U) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have same (t : Nat) : Legal (restrictMoves A T) n t ↔ Legal (restrictMoves A U) n t :=
      (same_moves hT).symm.trans (same_moves hU)
    have child (t) (ht : Legal (restrictMoves A T) n t) :
        zeroScore (restrictMoves A T) (n-t) = zeroScore (restrictMoves A U) (n-t) := by
      have pos := ht.2.1
      have fit := ht.2.2
      exact ih _ (by omega) (by omega) (by omega)
    rcases score_rule (restrictMoves A T) n with ⟨nt, vt⟩ | ⟨s, hs, vs, bs⟩
    · rcases score_rule (restrictMoves A U) n with ⟨_, vu⟩ | ⟨s, hs, _⟩
      · exact vt.trans vu.symm
      · exact False.elim (nt s ((same s).mpr hs))
    · rcases score_rule (restrictMoves A U) n with ⟨nu, _⟩ | ⟨t, ht, vt, bt⟩
      · exact False.elim (nu s ((same s).mp hs))
      · have ht' := (same t).mpr ht
        have l := bt s ((same s).mp hs)
        have r := bs t ht'
        rw [← child s hs] at l
        rw [child t ht'] at r
        omega

noncomputable def setScore (A : Nat → Prop) (n : Nat) : Int := zeroScore (restrictMoves A n) n

/-- The value obtained by truncation obeys the original minimax recurrence,
    including when the cutoff changes at each recursive call. -/
theorem set_minimax_rule (A : Nat → Prop) (n : Nat) :
    ((∀ t, ¬ SetLegal A n t) ∧ setScore A n = 0) ∨
    ∃ s, SetLegal A n s ∧ setScore A n = (s : Int)-setScore A (n-s) ∧
      ∀ t, SetLegal A n t → (t : Int)-setScore A (n-t) ≤ setScore A n := by
  have self := Nat.le_refl n
  have child (s) : zeroScore (restrictMoves A n) (n-s) = setScore A (n-s) :=
    score_cutoff (Nat.sub_le _ _) (Nat.le_refl _)
  rcases score_rule (restrictMoves A n) n with ⟨none, zero⟩ | ⟨s, leg, eq, best⟩
  · exact .inl ⟨fun t ht => none t ((same_moves self).mp ht), zero⟩
  · refine .inr ⟨s, (same_moves self).mpr leg, eq.trans (congrArg (fun z => (s : Int)-z) (child s)), ?_⟩
    intro t ht
    rw [← child t]
    exact best t ((same_moves self).mp ht)

theorem set_zero_error {A n p r B} (hp : SetOutcome A n p)
    (heap : p.1+p.2+r = n) (bounds : ∀ t, SetResidue A n t → t ≤ B) :
    -((B : Int)-r) ≤ (p.1 : Int)-p.2-setScore A n ∧
    (p.1 : Int)-p.2-setScore A n ≤ (B : Int)-r := by
  have self := Nat.le_refl n
  exact zero_error ((finite_restriction self).mp hp) heap
    (fun t ht => bounds t ((finite_residues self).mpr ht))

end Subtraction
