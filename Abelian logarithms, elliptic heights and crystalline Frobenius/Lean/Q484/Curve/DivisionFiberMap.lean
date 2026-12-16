import Q484.Curve.DivisionTensorReassoc
import Q484.Curve.DivisionTensorDimension
import Q484.Curve.DivisionPiOnto

namespace Q484.Curve
open scoped TensorProduct Classical
open Module
noncomputable section
variable (F K D : Type) [Field F] [CharZero F] [Field K] [CharZero K]
  [DivisionRing D] [Algebra ℚ D] [Algebra K D] [IsScalarTower ℚ K D]

def divisionFiberMap : (F ⊗[ℚ] D) →ₐ[F] (∀ σ : K →ₐ[ℚ] F, splitFiber D σ) :=
  { toFun := fun u σ => divisionTensorMap F K D σ u
    map_zero' := by ext σ; exact map_zero (divisionTensorMap F K D σ)
    map_one' := by ext σ; exact map_one (divisionTensorMap F K D σ)
    map_mul' := by intro a b; funext σ; exact map_mul (divisionTensorMap F K D σ) a b
    map_add' := by intro a b; funext σ; exact map_add (divisionTensorMap F K D σ) a b
    commutes' := by intro a; funext σ; exact (divisionTensorMap F K D σ).commutes a }

theorem divisionFiberMap_onto (σ : K →ₐ[ℚ] F) :
    Function.Surjective (fun u => divisionFiberMap F K D u σ) := by
  letI := σ.toAlgebra
  intro z
  change ∃ u, divisionTensorMap F K D σ u = z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0,map_zero _⟩
  | tmul a b => exact ⟨a ⊗ₜ[ℚ] b,divisionTensorMap_tmul F K D σ a b⟩
  | add _ _ h₁ h₂ =>
    obtain ⟨u,rfl⟩ := h₁
    obtain ⟨v,rfl⟩ := h₂
    exact ⟨u+v,map_add _ _ _⟩

theorem divisionFiberMap_center
    (c : (F ⊗[ℚ] K) →ₐ[F] ((K →ₐ[ℚ] F) → F))
    (hc : ∀ a b σ, c (a ⊗ₜ[ℚ] b) σ = a * σ b)
    (u : F ⊗[ℚ] K) (σ : K →ₐ[ℚ] F) :
    divisionFiberMap F K D
        (Algebra.TensorProduct.map (AlgHom.id ℚ F) (IsScalarTower.toAlgHom ℚ K D) u) σ =
      algebraMap F (splitFiber D σ) (c u σ) := by
  letI := σ.toAlgebra
  induction u using TensorProduct.induction_on with
  | zero => simp
  | add x y hx hy =>
    let j := Algebra.TensorProduct.map (AlgHom.id ℚ F) (IsScalarTower.toAlgHom ℚ K D)
    change divisionTensorMap F K D σ (j (x+y)) = _
    rw [map_add,map_add,map_add,Pi.add_apply,map_add]
    exact congrArg₂ (· + ·) hx hy
  | tmul a b =>
    rw [Algebra.TensorProduct.map_tmul,hc]
    change divisionTensorMap F K D σ (a ⊗ₜ[ℚ] algebraMap K D b) =
      (a * σ b) ⊗ₜ[K] (1 : D)
    rw [divisionTensorMap_tmul,Algebra.algebraMap_eq_smul_one,TensorProduct.tmul_smul]
    change (σ b * a) ⊗ₜ[K] (1 : D) = _
    rw [mul_comm]

end
end Q484.Curve

