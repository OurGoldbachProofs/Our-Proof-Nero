import Q484.Curve.DivisionFiberMap
import Q484.Curve.DivisionCenterTensor
import Q484.Curve.DivisionCentralSplit

namespace Q484.Curve
open scoped TensorProduct Classical
open Module
noncomputable section
variable (F K D : Type) [Field F] [CharZero F] [IsAlgClosed F] [Field K] [CharZero K]
  [DivisionRing D] [Algebra ℚ D] [Algebra K D] [IsScalarTower ℚ K D]
  [FiniteDimensional ℚ K] [FiniteDimensional K D]

set_option maxHeartbeats 1700000 in
def divisionFiberEquiv : (F ⊗[ℚ] D) ≃ₐ[F] (∀ σ : K →ₐ[ℚ] F, splitFiber D σ) := by
  letI : FiniteDimensional ℚ D := Module.Finite.trans K D
  let φ := divisionFiberMap F K D
  have hs : Function.Surjective φ := by
    apply division_pi_onto (F := F) φ.toRingHom (divisionFiberMap_onto F K D)
    intro f
    let c := divisionCenterTensor K F
    refine ⟨Algebra.TensorProduct.map (AlgHom.id ℚ F)
      (IsScalarTower.toAlgHom ℚ K D) (c.symm f),?_⟩
    intro σ
    refine (divisionFiberMap_center F K D c.toAlgHom
      (divisionCenterTensor_tmul K F) (c.symm f) σ).trans ?_
    exact congrArg (algebraMap F (splitFiber D σ)) (congrFun (c.apply_symm_apply f) σ)
  have hi : Function.Injective φ.toLinearMap :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := φ.toLinearMap)
      (divisionTensorDimension K F D)).mpr hs
  exact AlgEquiv.ofBijective φ ⟨hi,hs⟩

theorem division_splitting [Algebra.IsCentral K D] :
    ∃ n : ℕ, n ^ 2 = finrank K D ∧
      Nonempty ((F ⊗[ℚ] D) ≃ₐ[F] ((K →ₐ[ℚ] F) → Matrix (Fin n) (Fin n) F)) := by
  let τ : K →ₐ[ℚ] F := IsAlgClosed.lift
  have hs (σ : K →ₐ[ℚ] F) : ∃ n : ℕ,
      Nonempty (splitFiber D σ ≃ₐ[F] Matrix (Fin n) (Fin n) F) ∧ n ^ 2 = finrank K D := by
    letI := σ.toAlgebra
    exact division_central_split K D F
  obtain ⟨n,_,hn⟩ := hs τ
  have he (σ : K →ₐ[ℚ] F) : Nonempty (splitFiber D σ ≃ₐ[F] Matrix (Fin n) (Fin n) F) := by
    obtain ⟨m,hm,heq⟩ := hs σ
    have h : m = n := by
      by_contra h
      rcases lt_or_gt_of_ne h with hl | hl <;> nlinarith
    exact h ▸ hm
  exact ⟨n,hn,⟨(divisionFiberEquiv F K D).trans
    (AlgEquiv.piCongrRight fun σ => Classical.choice (he σ))⟩⟩

end
end Q484.Curve

