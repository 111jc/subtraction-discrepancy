import Additive
import Scoring

namespace Subtraction

theorem witness_gcd (a d : Nat) (ha : d < a) (div : d ∣ a) :
    let b := 2*a-d
    (a.gcd b).gcd (a+b) = d := by
  let b := 2*a-d
  let D := (a.gcd b).gcd (a+b)
  change D = d
  have hDa : D ∣ a := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
  have hDb : D ∣ b := Nat.dvd_trans (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
  have db : d ∣ b := by
    change d ∣ 2*a-d
    exact Nat.dvd_sub (by simpa [Nat.two_mul] using Nat.dvd_add div div) (Nat.dvd_refl d)
  apply Nat.dvd_antisymm
  · have h := Nat.dvd_sub (Nat.dvd_add hDa hDa) hDb
    have eq : a+a-b = d := by dsimp [b]; omega
    rwa [eq] at h
  · exact Nat.dvd_gcd (Nat.dvd_gcd div db) (Nat.dvd_add div db)

/-- On the sharp primitive family the antagonistic margin equals the minimax
    score; the friendly margin differs from it by a−1. -/
theorem sharp_zero (a : Nat) (ha : 2 ≤ a) :
    let b := 2*a-1
    let S := [a,b,a+b]
    let n := a+4*b
    let p := evaluate S true true n
    zeroScore S n = (b : Int) ∧ zeroScore S n - ((p.1 : Int) - p.2) = (a : Int)-1 := by
  let b := 2*a-1
  let S := [a,b,a+b]
  let n := a+4*b
  change zeroScore S n = (b : Int) ∧
    zeroScore S n - (((evaluate S true true n).1 : Int) - (evaluate S true true n).2) = (a : Int)-1
  have h1 : a < b := by dsimp [b]; omega
  have h2 : b < 2*a := by dsimp [b]; omega
  have h3 : n < 3*(a+b) := by dsimp [n]; omega
  have ef : evaluate S true true n = (a+2*b,2*b) :=
    first_band a b n true true h1 h2 (Nat.le_refl _) h3
  have ea : evaluate S false false n = (a+2*b,a+b) :=
    first_band a b n false false h1 h2 (Nat.le_refl _) h3
  have ep := evaluate_outcome S false false n
  rw [ea] at ep
  have rem : (a+2*b) + (a+b) + (a-1) = n := by dsimp [n,b]; omega
  have cap (t) (h : Residue S n t) : t ≤ a-1 := by
    have := residue_lt h (m := a) (by simp [S]) (by omega)
    omega
  have e := zero_error ep (r := a-1) (B := a-1) rem cap
  rw [ef]
  dsimp at e ⊢
  dsimp [b] at *
  omega

end Subtraction
