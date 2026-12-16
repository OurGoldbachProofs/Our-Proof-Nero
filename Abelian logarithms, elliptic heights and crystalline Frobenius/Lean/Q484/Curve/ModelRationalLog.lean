import Q484.Curve.ModelInclusion
import Q484.Rank.TensorLog

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
noncomputable section
variable {k F L : Type} [Field k] [Field F] [Algebra k F] [Field L] [Algebra ℚ L]
    {M : Type*} [AddCommGroup M] [Module ℚ M] {d : ℕ}
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]
    (rat : (ℚ ⊗[ℤ] B.points) ≃ₗ[ℚ] M) (logfac : A.points →+ (Fin d → L))

def modelRationalLog : M →+ (Fin d → L) :=
  ((rationalLift (logfac.comp (modelInclusion A B iso))).comp rat.symm.toLinearMap).toAddMonoidHom

theorem modelRationalLog_compat (b : B.points) :
    logfac (modelInclusion A B iso b) =
      modelRationalLog A B iso rat logfac (rat (rationalTensor B.points b)) := by
  change _ = rationalLift (logfac.comp (modelInclusion A B iso))
    (rat.symm (rat (rationalTensor B.points b)))
  rw [rat.symm_apply_apply, rationalLift_apply, AddMonoidHom.comp_apply]

end
end Q484.Curve
