import Q473Plus.Lie.NoLineDetect
namespace Q473Plus.Lie.Grid.Model
open Greenberg

def primaryDepth (C : ℕ → ℕ → ℕ) (D g d p : ℕ) : ℕ :=
  2 + Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2))) + Nat.log p D

def primaryExponent (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (C : ℕ → ℕ → ℕ) (D g d h p : ℕ) : ℕ :=
  fastBound theory mb (2*g) * primaryDepth C D g d p * 2^h

theorem primaryDepth_spec (C : ℕ → ℕ → ℕ) (D g d p : ℕ) :
    2 ≤ primaryDepth C D g d p ∧
    Nat.log p D + Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2))) < primaryDepth C D g d p := by
  unfold primaryDepth
  omega

theorem primaryExponent_formula (theory : ∀ r, Decomposition r) (mb : SectionTheorem)
    (C : ℕ → ℕ → ℕ) (D g d h p : ℕ) :
    primaryExponent theory mb C D g d h p =
      rankBound theory ((2*g)^2) * repBound mb (2*g) * (1 + (2*(2*g)^2 + 12)) *
        (2 + Nat.log p (C (2*g^2) (d*p^(2*(2*g)^2))) + Nat.log p D) * 2^h := rfl
end Q473Plus.Lie.Grid.Model
