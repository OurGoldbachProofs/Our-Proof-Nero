import Q473Plus.Lie.GenericRows
import Q473Plus.Lie.IntegralNewton
namespace Q473Plus.Lie.Grid
open Q473Plus.Effect.Atlas Triple LieAlgebra

theorem lie_certificate {σ : Type} {r : ℕ}
    (b : Fin r → Fin r → Fin r → Formula ℤ σ)
    (f : Fin r → Formula ℤ σ) (a : Formula ℤ σ) (F : List (Formula ℤ σ))
    (spec : ∀ (K : Type) [Field K] [CharZero K] [IsAlgClosed K] (ev : MvPolynomial σ ℤ →+* K),
      (∀ z ∈ F, ev (poly id z) = 0) → ev (poly id a) ≠ 0 →
      ∃ (B : (Fin r → K) →ₗ[K] (Fin r → K) →ₗ[K] (Fin r → K))
        (φ : (Fin r → K) →ₗ[K] K),
        (∀ v w k, B v w k = ∑ i, ∑ j, ev (poly id (b k i j)) * v i * w j) ∧
        (∀ v, φ v = ∑ i, ev (poly id (f i)) * v i) ∧
        (∀ x y z, B x (B y z) = B (B x y) z + B y (B x z)) ∧
        (∀ x y, B x y = -B y x) ∧
        (¬ layer B ⊤ r ≤ LinearMap.ker φ) ∧
        (∀ x, Triple.residual B x = 0 →
          LinearMap.range (linearD B x) = LinearMap.ker (linearE B x)) ∧
        ∃ (L : Type) (_ : LieRing L) (_ : LieAlgebra K L) (_ : FiniteDimensional K L)
          (_ : IsKilling K L) (i : L →ₗ[K] (Fin r → K)) (R : Submodule K (Fin r → K)) (m : ℕ),
          (∀ x y : L, i ⁅x,y⁆ = B (i x) (i y)) ∧ LinearMap.range i ⊔ R = ⊤ ∧
          layer B R m = ⊥) :
    (bracketTensor b f).generic a F := by
  intro K _ _ _ ev hF ha
  obtain ⟨B,φ,hb,hf,jac,skew,detect,whitehead,L,l₁,l₂,l₃,l₄,i,R,m,hi,levi,solv⟩ :=
    spec K ev hF ha
  have dim : Module.finrank K (Fin r → K) ≤ r := by simp
  rw [algebraic_levi B jac skew i hi R levi solv dim] at detect
  exact generic_rows b f ev B hb φ hf detect whitehead

end Q473Plus.Lie.Grid
