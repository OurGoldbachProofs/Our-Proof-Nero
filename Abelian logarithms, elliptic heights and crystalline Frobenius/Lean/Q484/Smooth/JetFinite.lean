import Mathlib

namespace Q484.Smooth

open scoped Kronecker

variable {A B F : Type*} [DecidableEq A]

noncomputable def finiteJet (J : Type*) [DecidableEq J] (G : A → Matrix B B ℂ) :
    Matrix ((A × B) × J) ((A × B) × J) ℂ :=
  Matrix.of fun y x => if y.1.1 = x.1.1 then
    if y.2 = x.2 then G y.1.1 y.1.2 x.1.2 else 0 else 0

variable {J : Type*} [Fintype A] [Fintype B] [Fintype F] [DecidableEq F]
    [Fintype J] [DecidableEq J]

theorem finiteJet_mul (G : A → Matrix B B ℂ) (χ : Matrix B F ℂ)
    (lam : A → F → ℂ) (h : ∀ a b f, (G a * χ) b f = lam a f * χ b f)
    (z : F → J → ℂ) (C : Matrix ((A × B) × J) (A × F) ℂ)
    (hC : ∀ y t x, C (y,t) x = ((1 : Matrix A A ℂ) ⊗ₖ χ) y x * z x.2 t) :
    finiteJet J G * C =
      C * Matrix.blockDiagonal (fun f => Matrix.diagonal (fun a => lam a f)) := by
  ext ⟨⟨a,b⟩,t⟩ ⟨x,f⟩ : 1
  have left : (finiteJet J G * C) ((a,b),t) (x,f) =
      ∑ d, G a b d * C ((a,d),t) (x,f) := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, finiteJet, ite_mul]
  have right : (C * Matrix.blockDiagonal (fun f => Matrix.diagonal (fun a => lam a f)))
      ((a,b),t) (x,f) = C ((a,b),t) (x,f) * lam x f := by
    simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.blockDiagonal,
      Matrix.diagonal_apply, mul_ite]
  rw [left, right]
  by_cases ha : a = x
  · subst x
    simp only [hC, Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul,
      ← mul_assoc, ← Finset.sum_mul]
    have hh := h a b f
    rw [Matrix.mul_apply] at hh
    rw [hh]
    ring
  · simp [hC, Matrix.kronecker_apply, Matrix.one_apply, ha]

end Q484.Smooth
