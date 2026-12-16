import Q484.Curve.DivisionWedderburn

namespace Q484.Curve
open Module
open scoped TensorProduct Classical
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency false

theorem sigma_central_split (F K D : Type) [Field F] [CharZero F] [IsAlgClosed F]
    [Field K] [CharZero K] [DivisionRing D] [Algebra ℚ D] [Algebra K D]
    [IsScalarTower ℚ K D] [FiniteDimensional ℚ K] [FiniteDimensional K D]
    [Algebra.IsCentral K D] :
    ∃ (n : ℕ) (W : (F ⊗[ℚ] D) ≃ₐ[F] ((K →ₐ[ℚ] F) → Matrix (Fin n) (Fin n) F)),
      n ^ 2 = finrank K D ∧ ∀ (b : K) (σ : K →ₐ[ℚ] F),
      W (1 ⊗ₜ[ℚ] algebraMap K D b) σ = algebraMap F (Matrix (Fin n) (Fin n) F) (σ b) := by
  obtain ⟨n,hn,_⟩ := division_splitting F K D
  have he (σ : K →ₐ[ℚ] F) : Nonempty (splitFiber D σ ≃ₐ[F] Matrix (Fin n) (Fin n) F) := by
    letI := σ.toAlgebra
    obtain ⟨m,hm,heq⟩ := division_central_split K D F
    have h : m = n := by
      by_contra h
      rcases lt_or_gt_of_ne h with hl | hl <;> nlinarith
    exact h ▸ hm
  let E := fun σ => Classical.choice (he σ)
  refine ⟨n,(divisionFiberEquiv F K D).trans (AlgEquiv.piCongrRight E),hn,?_⟩
  intro b σ
  have h := divisionFiberMap_center F K D (divisionCenterTensor K F).toAlgHom
    (divisionCenterTensor_tmul K F) (1 ⊗ₜ[ℚ] b) σ
  rw [Algebra.TensorProduct.map_tmul] at h
  change divisionFiberMap F K D (1 ⊗ₜ[ℚ] algebraMap K D b) σ =
    algebraMap F (splitFiber D σ) (divisionCenterTensor K F (1 ⊗ₜ[ℚ] b) σ) at h
  rw [divisionCenterTensor_tmul,one_mul] at h
  exact (congrArg (E σ) h).trans ((E σ).commutes (σ b))

noncomputable section
variable (F D : Type) [Field F] [CharZero F] [IsAlgClosed F] [DivisionRing D]
  [Algebra ℚ D] [FiniteDimensional ℚ D]
local instance sigmaCenterSplittingField : Field (divisionCenter D) := divisionCenterField D
attribute [local instance] divisionCenterAlgebra
local instance sigmaCenterSplittingModule : Module (divisionCenter D) D := (divisionCenterAlgebra D).toModule

theorem sigma_center_split :
    ∃ (n : ℕ) (W : (F ⊗[ℚ] D) ≃ₐ[F] ((divisionCenter D →ₐ[ℚ] F) → Matrix (Fin n) (Fin n) F)),
      n ^ 2 = finrank (divisionCenter D) D ∧ ∀ (b : divisionCenter D) (σ : divisionCenter D →ₐ[ℚ] F),
      W (1 ⊗ₜ[ℚ] (b : D)) σ = algebraMap F (Matrix (Fin n) (Fin n) F) (σ b) := by
  letI := divisionCenter_tower D
  have dfin := divisionCenter_finite_over D (divisionCenter D)
  letI : CharZero (divisionCenter D) := charZero_of_injective_algebraMap
    (algebraMap ℚ (divisionCenter D)).injective
  have aux (K : Type) [Field K] [CharZero K] :
      ∀ [Algebra ℚ K] [Algebra K D] [IsScalarTower ℚ K D] [FiniteDimensional ℚ K]
        [FiniteDimensional K D] [Algebra.IsCentral K D],
      ∃ (n : ℕ) (W : (F ⊗[ℚ] D) ≃ₐ[F] ((K →ₐ[ℚ] F) → Matrix (Fin n) (Fin n) F)),
        n ^ 2 = finrank K D ∧ ∀ (b : K) (σ : K →ₐ[ℚ] F),
        W (1 ⊗ₜ[ℚ] algebraMap K D b) σ = algebraMap F (Matrix (Fin n) (Fin n) F) (σ b) := by
    let canonical : Algebra ℚ K := inferInstance
    intro hq hd ht hf hfd hc
    have eq : hq = canonical := Subsingleton.elim _ _
    subst hq
    exact sigma_central_split F K D
  exact @aux (divisionCenter D) (divisionCenterField D) inferInstance
    (Subalgebra.center ℚ D).algebra (divisionCenterAlgebra D) (divisionCenter_tower D) (divisionCenter_finite D)
    dfin (divisionCenter_central D)

end
end Q484.Curve
