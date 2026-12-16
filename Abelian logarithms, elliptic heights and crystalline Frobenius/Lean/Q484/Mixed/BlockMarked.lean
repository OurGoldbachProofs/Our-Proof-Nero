import Q484.Mixed.ComplexDivision

open Q484.Geometry Q484.Readout CategoryTheory
open scoped CategoryTheory.MonObj

namespace Q484.Mixed

theorem mixed_exp_marked {K I : Type} [Field K] [Algebra K ℂ]
    {A : AbelianVariety K} {V : Type*} [AddCommGroup V] [Module ℂ V]
    (Ω : Type) [Field Ω] [Algebra K Ω] [Algebra Ω ℂ] [IsScalarTower K Ω ℂ]
    (E : VectorExtension A) (T : Type) (R : E.points × Additive (T → Kˣ))
    (exp : V →+ fieldRows E.total ℂ) (e : (I → ℂ) ≃ₗ[ℂ] V) (u : V)
    (hu : exp u = towerPoints K Ω ℂ E.total
      (restrictPoints E.total (fieldPointArrow K Ω) R.1)) :
    ∃ w : T → ℂ, complexTorusExp w =
      (vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T R)).2 ∧
      complexProductExp (exp.comp e.toLinearMap.toAddMonoidHom)
        (Sum.elim (e.symm u) (complexTorusFrame.symm w)) =
      vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T R) := by
  let y := vectorEmbedding E T (towerPoints K Ω ℂ E.total) (algebraMap Ω ℂ) (vectorMarked E T R)
  obtain ⟨w, hw⟩ := complexTorusExp_onto y.2
  refine ⟨w, hw, Prod.ext ?_ ?_⟩
  · change exp (e (e.symm u)) = y.1
    rw [LinearEquiv.apply_symm_apply]
    exact hu
  · change complexTorusExp (complexTorusFrame (complexTorusFrame.symm w)) = y.2
    rw [LinearEquiv.apply_symm_apply]
    exact hw

end Q484.Mixed
