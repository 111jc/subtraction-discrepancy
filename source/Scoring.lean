import Discrepancy

/-! Comparison with the zero-sum score, with terminal-remainder-dependent error. -/
namespace Subtraction

/-- The subtraction-game minimax recurrence. The empty set of moves scores zero. -/
def zeroScore (S : List Nat) (n : Nat) : Int :=
  ((S.filterMap fun s => if _h : 0 < s ∧ s ≤ n then
    some ((s : Int) - zeroScore S (n-s)) else none).max?).getD 0
termination_by n
decreasing_by omega

theorem score_rule (S : List Nat) (n : Nat) :
    ((∀ t, ¬ Legal S n t) ∧ zeroScore S n = 0) ∨
    ∃ s, Legal S n s ∧ zeroScore S n = (s : Int) - zeroScore S (n-s) ∧
      ∀ t, Legal S n t → (t : Int) - zeroScore S (n-t) ≤ zeroScore S n := by
  let score := fun t : Nat => (t : Int) - zeroScore S (n-t)
  let entries := S.filterMap (fun t => if 0 < t ∧ t ≤ n then some (score t) else none)
  have recEq : zeroScore S n = entries.max?.getD 0 := by
    conv => lhs; rw [zeroScore]
    rfl
  have member (t) (ht : Legal S n t) : score t ∈ entries := by
    exact List.mem_filterMap.mpr ⟨t, ht.1, by simp [ht.2]⟩
  cases h : entries.max? with
  | none =>
    have nil := List.max?_eq_none_iff.mp h
    refine .inl ⟨?_, by simp [recEq, h]⟩
    intro t ht
    have bad := member t ht
    rw [nil] at bad
    cases bad
  | some z =>
    letI : Std.Antisymm (· ≤ · : Int → Int → Prop) := ⟨fun _ _ => Int.le_antisymm⟩
    have spec := (List.max?_eq_some_iff (fun x : Int => Int.le_refl x)
      (fun x y : Int => by
        by_cases hh : x ≤ y
        · exact .inr (Int.max_eq_right hh)
        · exact .inl (Int.max_eq_left (by omega)))
      (fun a b c : Int => by omega)).mp h
    obtain ⟨s, hs, he⟩ := List.mem_filterMap.mp spec.1
    by_cases ok : 0 < s ∧ s ≤ n
    · have e : score s = z := by simpa [ok] using he
      refine .inr ⟨s, ⟨hs, ok⟩, ?_, ?_⟩
      · simpa [recEq, h] using e.symm
      · intro t ht
        simpa [recEq, h] using spec.2 _ (member t ht)
    · simp [ok] at he

private theorem security {S n p B} (hp : Outcome S n p)
    (bounds : ∀ r, Residue S n r → r ≤ B) :
    (n : Int) + zeroScore S n ≤ 2*(p.1 : Int) + B ∧
    (n : Int) - zeroScore S n ≤ 2*(p.2 : Int) + B := by
  induction n using Nat.strongRecOn generalizing p with
  | ind n ih =>
    cases hp with
    | stop noMove =>
      have hb := bounds n (.stop noMove)
      rcases score_rule S n with ⟨_, hz⟩ | ⟨s, hs, _⟩
      · simp [hz]; omega
      · exact False.elim (noMove s hs)
    | @play _ s hs v sub best =>
      rcases score_rule S n with ⟨none, _⟩ | ⟨t, ht, hz, greatest⟩
      · exact False.elim (none s hs)
      have child (k : Nat) (hk : Legal S n k) :=
        ih (n-k) (by have := hk.2.1; have := hk.2.2; omega) (sub k hk)
          (fun r hr => bounds r (.step hk hr))
      have cert1 := (child t ht).2
      have cert2 := (child s hs).1
      have own := best t ht
      have alt := greatest s hs
      have st := hs.2.2
      have tt := ht.2.2
      dsimp [takePay]
      omega

/-- Writing r for the actual residue and B for any upper bound on reachable
    residues, the signed difference from the zero-sum score is within ±(B-r). -/
theorem zero_error {S n p r B} (hp : Outcome S n p)
    (heap : p.1+p.2+r = n) (bounds : ∀ t, Residue S n t → t ≤ B) :
    -((B : Int)-r) ≤ (p.1 : Int)-p.2-zeroScore S n ∧
    (p.1 : Int)-p.2-zeroScore S n ≤ (B : Int)-r := by
  obtain ⟨h1, h2⟩ := security hp bounds
  omega

end Subtraction
