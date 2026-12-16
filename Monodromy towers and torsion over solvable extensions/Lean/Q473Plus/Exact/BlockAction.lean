import Q473Plus.Exact.HomogeneousLie
namespace Q473Plus.Exact
open Module
variable {p : ℕ} [Fact p.Prime] {A : Type} [Ring A] [Algebra ℚ_[p] A]

noncomputable def rawBlock (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] A]
    {n : ℕ} (x y : A) (w : BlockWord n) :=
  ((w.blocks.map Nat.factorial).prod : ℚ_[p])⁻¹ • (w.letters.map (DynkinLetter.eval x y)).prod

noncomputable def rawLog (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] A] (a : ExpWord) (x y : A) (n : ℕ) :=
  ∑ k ∈ Finset.Icc 1 n, ((-1 : ℚ_[p])^(k+1) / k) •
    (((a.table.power k) n).map (rawBlock p x y)).sum

theorem letter_action (x y : A) (a : DynkinLetter) :
    a.eval (bracketAction ℚ_[p] x) (bracketAction ℚ_[p] y) =
      bracketAction ℚ_[p] (a.eval x y) := by
  cases a <;> simp [DynkinLetter.eval,bracket_neg]

variable {V : Type} [NormedRing V] [NormedAlgebra ℚ_[p] V] [Module ℤ_[p] V]
theorem word_action (B : V →ₗ[ℤ_[p]] V →ₗ[ℤ_[p]] V) (br : ∀ x y, B x y = x*y-y*x)
    (x y : V) (l : List DynkinLetter) (ne : l ≠ []) :
    ((l.map (DynkinLetter.eval (bracketAction ℚ_[p] x) (bracketAction ℚ_[p] y))).prod
      ((0 : V),1)) = (rightBracket B x y l,0) := by
  induction l with
  | nil => contradiction
  | cons a l ih =>
    rw [List.map_cons,List.prod_cons,mul_apply_eq_comp,letter_action]
    cases l with
    | nil => simp [bracketAction,rightBracket]
    | cons b l =>
      rw [ih (by simp),rightBracket,br]
      simp [bracketAction]
end Q473Plus.Exact
