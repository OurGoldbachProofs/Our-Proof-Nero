import Q473Plus.Exact.DegreeAction
namespace Q473Plus.Exact
open Module
variable {K A : Type} [Field K] [Ring A] [Algebra K A]

inductive LiePolynomial (K : Type) : ℕ → Type where
  | generator (a : DynkinLetter) : LiePolynomial K 1
  | zero (n : ℕ) : LiePolynomial K n
  | add {n} (u v : LiePolynomial K n) : LiePolynomial K n
  | scale {n} (c : K) (u : LiePolynomial K n) : LiePolynomial K n
  | bracket {m n} (u : LiePolynomial K m) (v : LiePolynomial K n) : LiePolynomial K (m+n)

def LiePolynomial.eval (x y : A) : {n : ℕ} → LiePolynomial K n → A
  | _, .generator a => a.eval x y
  | _, .zero _ => 0
  | _, .add u v => u.eval x y + v.eval x y
  | _, .scale c u => c • u.eval x y
  | _, .bracket u v => u.eval x y * v.eval x y - v.eval x y * u.eval x y

theorem LiePolynomial.degree {n : ℕ} (u : LiePolynomial K n) (x y : A) :
    DegreeAction n (u.eval x y) (u.eval (bracketAction K x) (bracketAction K y)) := by
  induction u with
  | generator a =>
    cases a <;> simp only [eval,DynkinLetter.eval,← bracket_neg] <;> exact degree_letter _
  | zero n =>
    intro v
    simp [eval]; rfl
  | add u v hu hv => exact degree_add hu hv
  | scale c u hu => exact degree_smul c hu
  | bracket u v hu hv => exact degree_bracket hu hv

theorem LiePolynomial.projection {n : ℕ} (u : LiePolynomial K n) (x y : A) :
    (u.eval (bracketAction K x) (bracketAction K y) ((0 : A),1)).1 = n • u.eval x y := by
  rw [u.degree x y _]
  simp
end Q473Plus.Exact
