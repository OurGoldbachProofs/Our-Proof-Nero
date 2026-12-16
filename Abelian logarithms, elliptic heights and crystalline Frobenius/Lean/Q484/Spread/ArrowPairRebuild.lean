import Q484.Spread.ArrowPair
import Q484.Spread.KernelDescent
import Q484.Spread.Pair

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Q484.Spread

set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 2000000

/-- Simultaneous number-field models of an abelian variety and its vector
extension, preserving the projection and the dimension of the vector kernel. -/
theorem exists_extension_model {K : Type} [Field K] [CharZero K]
    [Algebra.IsAlgebraic ℚ K] {B : AbelianVariety K} (V : VectorExtension B) :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F) (_ : Algebra F K)
      (A : AbelianVariety F) (U : VectorExtension A)
      (M : Model A.variety B.variety) (P : Model U.total V.total),
      IsMonHom M.overIso.hom ∧ IsMonHom P.overIso.hom ∧
      V.projection.left ≫ M.proj = P.proj ≫ U.projection.left ∧ U.degree = V.degree := by
  obtain ⟨F, f, nf, alg, A, X, g, c, N, M, hn, hm, _, _⟩ := pairedGroupModels V
  have : Algebra.IsAlgebraic F K := Algebra.IsAlgebraic.tower_top (K := ℚ) F
  obtain ⟨E, hE, M', N', _, _, hm', hn', p, k, hp, hk⟩ := descendArrowPair V M N
  let U := descendExtension (A := baseChangeAbelian E A) V M' N' p k hp hk
  exact ⟨E, inferInstance, NumberField.of_module_finite F E, inferInstance,
    baseChangeAbelian E A, U, N', M', hn', hm', hp, rfl⟩

end Q484.Spread
