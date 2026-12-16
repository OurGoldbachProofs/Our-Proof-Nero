import Mathlib

namespace Q484.Mixed

open Matrix

variable {F A T : Type*} [Field F] [Fintype A] [Fintype T]
  [DecidableEq A] [DecidableEq T]

def period (Ω : Matrix A A F) (τ : F) : Matrix (A ⊕ T) (A ⊕ T) F :=
  fromBlocks Ω 0 0 (τ • (1 : Matrix T T F))

theorem period_mul (Ω Ψ : Matrix A A F) (τ σ : F)
    (h : Ω * Ψ = 1) (hs : τ * σ = 1) :
    period (T := T) Ω τ * period Ψ σ = 1 := by
  rw [period, period, fromBlocks_multiply]
  simp only [mul_zero, zero_mul, add_zero, zero_add, h, Matrix.smul_mul,
    Matrix.mul_smul, one_mul, smul_smul, hs, one_smul]
  ext i j
  cases i <;> cases j <;> simp [Matrix.one_apply]
  rw [mul_comm σ τ, hs]

theorem period_inverse (Ω Ψ : Matrix A A F) (τ : F)
    (h : Ω * Ψ = 1) (h' : Ψ * Ω = 1) (ht : τ ≠ 0) :
    period (T := T) Ω τ * period Ψ τ⁻¹ = 1 ∧
    period (T := T) Ψ τ⁻¹ * period Ω τ = 1 :=
  ⟨period_mul _ _ _ _ h (mul_inv_cancel₀ ht),
   period_mul _ _ _ _ h' (inv_mul_cancel₀ ht)⟩

theorem period_U (Ψ : Matrix A A F) (τ : F) (ht : τ ≠ 0) :
    τ • period (T := T) Ψ τ⁻¹ =
      fromBlocks (τ • Ψ) 0 0 (1 : Matrix T T F) := by
  ext i j
  cases i <;> cases j <;> simp [period, smul_eq_mul, ← mul_assoc, ht]

theorem period_empty [IsEmpty A] (Ω : Matrix A A F) (τ : F)
    (i j : A ⊕ T) :
    period Ω τ i j = (τ • (1 : Matrix (A ⊕ T) (A ⊕ T) F)) i j := by
  cases i with
  | inl a => exact isEmptyElim a
  | inr i =>
    cases j with
    | inl a => exact isEmptyElim a
    | inr j => simp [period, Matrix.one_apply]

section Increment

variable {V : Type*} [AddCommGroup V] [Module F V] {ι : Type*}

def mixedIncrement (Ω : V ≃ₗ[F] V) (z : V) :
    (F × V × (ι → V)) ≃ (F × V × (ι → V)) where
  toFun a := (a.1, Ω a.2.1 + a.1 • z, fun i => Ω (a.2.2 i))
  invFun a := (a.1, Ω.symm (a.2.1 - a.1 • z), fun i => Ω.symm (a.2.2 i))
  left_inv := by intro a; simp
  right_inv := by intro a; simp

def mixedK (z : V) (a : F × V × (ι → V)) : F × V × (ι → V) :=
  (a.1, a.2.1 - a.1 • z, a.2.2)

def mixedD (τ : F) (U : V → V) (a : F × V × (ι → V)) : F × V × (ι → V) :=
  (τ * a.1, U a.2.1, fun i => U (a.2.2 i))

theorem mixed_increment_action (Ω : V ≃ₗ[F] V) (τ : F) (z : V)
    (a : F × V × (ι → V)) :
    τ • (mixedIncrement Ω z).symm a =
      mixedD τ (fun v => τ • Ω.symm v) (mixedK z a) := by
  rfl

end Increment
end Q484.Mixed
