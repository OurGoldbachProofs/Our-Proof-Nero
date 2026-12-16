import Q484.Curve.SigmaRankSaturation
import Q484.Rank.Upper

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank Module
open scoped TensorProduct CategoryTheory.MonObj
attribute [local instance] fieldPointModule endTensorModule endTensorTower
set_option maxHeartbeats 1600000

theorem sigmaRationalLogBound {G H L : Type*} [AddCommGroup G] [AddCommGroup H]
    [Field L] [CharZero L] [FiniteDimensional ℚ (ℚ ⊗[ℤ] G)] {d : ℕ}
    (i : G →+ H) (log : H →+ (Fin d → L)) :
    finrank L (Submodule.span L (log '' (i.range : Set H))) ≤ finrank ℚ (ℚ ⊗[ℤ] G) := by
  let U : Submodule ℚ (ℚ ⊗[ℤ] G) := ⊤
  let l := rationalLift (log.comp i)
  have h : Submodule.span L (log '' (i.range : Set H)) ≤
      Submodule.span L (l '' (U : Set (ℚ ⊗[ℤ] G))) := by
    apply Submodule.span_mono
    rintro _ ⟨_,⟨x,rfl⟩,rfl⟩
    exact ⟨rationalTensor G x,Submodule.mem_top,rationalLift_apply (log.comp i) x⟩
  have hb := (Submodule.finrank_mono h).trans ((log_span_finrank_le U l).trans (min_le_left _ _))
  simpa only [U, finrank_top] using hb

theorem sigmaSmallProper {k F L : Type} [Field k] [Field F] [Field L] [CharZero L]
    [Algebra k F] {m d : ℕ} (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]
    {D : Type*} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    (R : (ℚ ⊗[ℤ] fieldEndRing B F) ≃ₐ[ℚ] D) (log : A.points →+ (Fin d → L)) :
    letI := fieldEndBasisModule B F R
    let Γ := (modelInclusion A B iso).range
    Basis (Fin m) D (ℚ ⊗[ℤ] B.points) → m * finrank ℚ D < d →
    Submodule.span L (log '' (Γ : Set A.points)) ≠ ⊤ := by
  letI := fieldEndBasisModule B F R
  letI := fieldEndBasisTower B F R
  dsimp only
  intro P small full
  let t := P.equivFun.restrictScalars ℚ
  letI : FiniteDimensional ℚ (ℚ ⊗[ℤ] B.points) :=
    FiniteDimensional.of_injective t.toLinearMap t.injective
  have h := sigmaRationalLogBound (modelInclusion A B iso) log
  rw [full, finrank_top, finrank_pi, Fintype.card_fin, t.finrank_eq, finrank_pi_fintype] at h
  exact small.not_ge (by simpa using h)

end Q484.Curve
