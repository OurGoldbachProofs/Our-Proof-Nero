import Q484.Curve.AmbientGlobalLog
import Q484.Curve.AmbientGermUnique
import Q484.Curve.AffineDense
import Q484.Curve.ComplexPadicDense

namespace Q484.Curve
open Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] VectorExtension.ambientTopology

variable {F : Type} [Field F] [CharZero F] [Algebra.IsAlgebraic ℚ F] [IsAlgClosed F]
    {A : AbelianVariety F} (E : VectorExtension A)
    (p : ℕ) [Fact p.Prime] [Algebra F (PadicComplex p)]

theorem cp_global_log {d : ℕ} (C : E.parameters (Fin d)) (good : E.goodParameters C) :
    ∃ H : E.ambientPoints (PadicComplex p) →+ (Fin d → PadicComplex p),
      Continuous H ∧ AmbientLogGerm E C H ∧
      E.normalizedLog p C (H.comp (restrictPoints E.total (fieldPointArrow F (PadicComplex p)))) ∧
      ∀ G : E.ambientPoints (PadicComplex p) →+ (Fin d → PadicComplex p),
        AmbientLogGerm E C G → G = H := by
  have dense := ambient_dense_of_field E (complexPadicDense F p)
  obtain ⟨l,hl,_⟩ := E.exists_unique_normalizedLog (L := PadicComplex p) p C good
  obtain ⟨H,hH,he,hg⟩ := ambient_global_log E C p good l hl dense
  refine ⟨H,hH,hg,?_,fun G hG => hG.unique p good dense hg⟩
  have eq : H.comp (restrictPoints E.total (fieldPointArrow F (PadicComplex p))) = l :=
    AddMonoidHom.ext he
  rwa [eq]

end Q484.Curve
