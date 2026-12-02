import Discrepancy

/-! Exact initial payoffs and sharp examples for additive three-action games. -/
namespace Subtraction

/-- Values of the additive game on the strip h < 3(a+b), for a < b < 2a. -/
def strip (f : Bool) (a b n : Nat) : Pay :=
  let c := a + b
  if n < a then (0, 0)
  else if n < b then (a, 0)
  else if n < c then (b, 0)
  else if n < c + a then (c, 0)
  else if n < c + b then (c, a)
  else if n < 2*c then (c, b)
  else if n < c + 2*b then (c, c)
  else if n < 2*c + a then (2*b, c)
  else if n < 2*c + b then (c + a, c)
  else if n < a + 4*b then (c + b, c)
  else (c + b, if f then 2*b else c)

private def offer (v : Nat → Pay) (n s : Nat) : Pay :=
  if 0 < s ∧ s ≤ n then takePay s (v (n - s)) else (0, 0)

private theorem triple_recurrence (a b : Nat) (f g : Bool) (n : Nat) :
    evaluate [a, b, a+b] f g n =
    better f (offer (evaluate [a, b, a+b] g f) n a)
      (better f (offer (evaluate [a, b, a+b] g f) n b)
        (better f (offer (evaluate [a, b, a+b] g f) n (a+b)) (0,0))) := by
  conv => lhs; rw [evaluate]
  rfl

-- These rules contract one comparison of already evaluated pairs at a time.
private theorem win_left {f x y z w} (lt : z < x) :
    better f (x,y) (z,w) = (x,y) := by simp [better, lt]
private theorem win_right {f x y z w} (lt : x < z) :
    better f (x,y) (z,w) = (z,w) := by simp [better, lt, show ¬z<x by omega]
private theorem tie_FL {x y z w} (eq : x=z) (le : w≤y) :
    better true (x,y) (z,w) = (x,y) := by simp [better, eq, le]
private theorem tie_FR {x y z w} (eq : x=z) (lt : y<w) :
    better true (x,y) (z,w) = (z,w) := by simp [better, eq, show ¬w≤y by omega]
private theorem tie_AL {x y z w} (eq : x=z) (le : y≤w) :
    better false (x,y) (z,w) = (x,y) := by simp [better, eq, le]
private theorem tie_AR {x y z w} (eq : x=z) (lt : w<y) :
    better false (x,y) (z,w) = (z,w) := by simp [better, eq, show ¬y≤w by omega]

-- In each cell all option values and all lexicographic comparisons are linear.
local macro "check_cell" : tactic => `(tactic|
  (simp (disch := omega) only [offer, if_pos, if_neg]
   simp (disch := omega) only [strip, if_pos, if_neg, takePay, Prod.fst, Prod.snd]
   cases ‹Bool› <;> simp (disch := omega) only [win_left, win_right, tie_FL, tie_FR,
     tie_AL, tie_AR, Bool.false_eq_true, if_true, if_false, Prod.mk.injEq,
     and_true, true_and, Nat.add_zero] <;> omega))

set_option maxHeartbeats 6000000 in
private theorem strip_step (a b n : Nat) (f : Bool)
    (hab : a < b) (hba : b < 2*a) (hn : n < 3*(a+b)) :
    better f (offer (strip f a b) n a)
      (better f (offer (strip f a b) n b) (better f (offer (strip f a b) n (a+b)) (0,0)))
      = strip f a b n := by
  by_cases h1 : n < a
  · check_cell
  by_cases h2 : n < b
  · check_cell
  by_cases h3 : n < 2*a
  · check_cell
  by_cases h4 : n < a+b
  · check_cell
  by_cases h5 : n < 2*b
  · check_cell
  by_cases h6 : n < 2*a+b
  · check_cell
  by_cases h7 : n < a+2*b
  · check_cell
  by_cases h8 : n < 3*a+b
  · check_cell
  by_cases h9 : n < 2*a+2*b
  · check_cell
  by_cases h10 : n < a+3*b
  · check_cell
  by_cases h11 : n < 3*a+2*b
  · check_cell
  by_cases h12 : n < 2*a+3*b
  · check_cell
  by_cases h13 : n < a+4*b
  · by_cases h14 : n < 4*a+2*b <;> check_cell
  by_cases h14 : n < 4*a+2*b <;> check_cell

private theorem strip_early (a b n : Nat) (f g : Bool) (h : n < a + 4*b) :
    strip f a b n = strip g a b n := by simp [strip, h]

private theorem offer_congr {v w : Nat → Pay} {n s : Nat}
    (agree : 0 < s → s ≤ n → v (n-s) = w (n-s)) : offer v n s = offer w n s := by
  by_cases h : 0 < s ∧ s ≤ n
  · simp [offer, h, agree h.1 h.2]
  · simp [offer, h]

/-- Complete payoff table up to 3(a+b), including all four conventions. -/
theorem strip_correct (a b n : Nat) (f g : Bool)
    (hab : a < b) (hba : b < 2*a) (hn : n < 3*(a+b)) :
    evaluate [a,b,a+b] f g n = strip f a b n := by
  induction n using Nat.strongRecOn generalizing f g with
  | ind n ih =>
    have agree (s : Nat) (hs : a ≤ s) :
        offer (evaluate [a,b,a+b] g f) n s = offer (strip f a b) n s := by
      apply offer_congr
      intro pos fit
      calc
        _ = strip g a b (n-s) := ih _ (by omega) g f (by omega)
        _ = _ := strip_early _ _ _ _ _ (by omega)
    rw [triple_recurrence, agree a (by omega), agree b (by omega), agree (a+b) (by omega)]
    exact strip_step a b n f hab hba hn

theorem first_band (a b n : Nat) (f g : Bool) (hab : a < b) (hba : b < 2*a)
    (lo : a+4*b ≤ n) (hi : n < 3*(a+b)) :
    evaluate [a,b,a+b] f g n = (a+2*b, if f then 2*b else a+b) := by
  rw [strip_correct a b n f g hab hba hi]
  simp (disch := omega) only [strip, if_pos, if_neg, Prod.mk.injEq, and_true]
  omega

theorem no_earlier (a b n : Nat) (f g f' g' : Bool) (hab : a < b) (hba : b < 2*a)
    (hn : n < a+4*b) :
    evaluate [a,b,a+b] f g n = evaluate [a,b,a+b] f' g' n := by
  have hi : n < 3*(a+b) := by omega
  rw [strip_correct a b n f g hab hba hi, strip_correct a b n f' g' hab hba hi]
  exact strip_early _ _ _ _ _ hn

/-- The first interval of disagreement is maximal. All conventions reunite at 3c. -/
theorem return_at (a b : Nat) (f g : Bool) (hab : a < b) (hba : b < 2*a) :
    evaluate [a,b,a+b] f g (3*(a+b)) = (2*(a+b), a+b) := by
  have eq (s : Nat) : offer (evaluate [a,b,a+b] g f) (3*(a+b)) s =
      offer (strip g a b) (3*(a+b)) s := by
    apply offer_congr
    intro pos fit
    exact strip_correct _ _ _ _ _ hab hba (by omega)
  rw [triple_recurrence, eq a, eq b, eq (a+b)]
  simp (disch := omega) only [offer, if_pos, if_neg]
  simp (disch := omega) only [strip, if_pos, if_neg, takePay, Prod.fst, Prod.snd]
  simp (disch := omega) only [win_left, win_right, Prod.mk.injEq, and_true]
  omega

theorem band_gap (a b n : Nat) (hab : a < b) (hba : b < 2*a)
    (lo : a+4*b ≤ n) (hi : n < 3*(a+b)) :
    distance (evaluate [a,b,a+b] true true n) (evaluate [a,b,a+b] false false n) = b-a := by
  rw [first_band a b n true true hab hba lo hi, first_band a b n false false hab hba lo hi]
  simp [distance, gap] <;> omega

/-- Sharp for b=2a-d. If d divides a then d is the gcd of the three moves. -/
theorem attains (a d : Nat) (hd : 0 < d) (ha : d < a) :
    let b := 2*a-d
    let n := a+4*b
    distance (evaluate [a,b,a+b] true true n) (evaluate [a,b,a+b] false false n) = a-d := by
  dsimp only
  rw [band_gap a (2*a-d) _ (by omega) (by omega) (by omega) (by omega)]
  omega

theorem integer_ratio (a k n : Nat) (f g f' g' : Bool) (ha : 0 < a) :
    evaluate [a,k*a,a+k*a] f g n = evaluate [a,k*a,a+k*a] f' g' n := by
  apply unique_of_min_divides (evaluate_outcome _ _ _ _) (evaluate_outcome _ _ _ _)
    (m := a) (by simp) ha
  have mul : a ∣ k*a := ⟨k, Nat.mul_comm k a⟩
  intro s hs
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
  rcases hs with e | e | e
  · exact e ▸ Nat.dvd_refl a
  · exact e ▸ mul
  · exact e ▸ Nat.dvd_add (Nat.dvd_refl a) mul

theorem exact_max_lower (M : Nat) (hM : 7 ≤ M) :
    ∃ a b n, 0 < a ∧ a < b ∧ b < M ∧ a+b = M ∧
      distance (evaluate [a,b,M] true true n) (evaluate [a,b,M] false false n) =
        M - 2*(M/3) - 2 ∧ M ≤ 3*(M - 2*(M/3) - 2) + 6 := by
  let a := M / 3 + 1
  let b := M - a
  have h1 : a < b := by dsimp [a,b]; omega
  have h2 : b < 2*a := by dsimp [a,b]; omega
  have hm : a+b = M := by dsimp [a,b]; omega
  refine ⟨a, b, a+4*b, by dsimp [a]; omega, h1, by omega, hm, ?_⟩
  rw [← hm, band_gap a b _ h1 h2 (by omega) (by omega)]
  dsimp [a,b]
  omega

end Subtraction
