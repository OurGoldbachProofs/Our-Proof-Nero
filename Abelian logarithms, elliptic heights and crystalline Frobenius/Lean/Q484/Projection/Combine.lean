import Q484.Projection.Bounds
import Q484.Projection.Estimate
import Q484.Projection.FixedData
import Q484.Projection.LocalizedGenerate

namespace Q484.Projection
open MvPolynomial Q484.PositiveSection
attribute [local instance] FractionRing.liftAlgebra
set_option maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency false

variable {F B I ι σ K L : Type} [Field F] 
    [Fintype I] [Fintype ι] [DecidableEq ι] [Fintype σ] [CommRing B] [IsDomain B]
    [Algebra F B] [Algebra (MvPolynomial σ F) B] [IsScalarTower F (MvPolynomial σ F) B]
    [Module.Finite (MvPolynomial σ F) B]
    [Field K] [Field L] [Algebra (MvPolynomial σ F) K] [IsFractionRing (MvPolynomial σ F) K]
    [Algebra B L] [IsFractionRing B L] [Algebra K L] [Algebra (MvPolynomial σ F) L]
    [IsScalarTower (MvPolynomial σ F) K L] [IsScalarTower (MvPolynomial σ F) B L]
    [FiniteDimensional K L] [Algebra.IsSeparable K L]

theorem combine_chart [IsIntegrallyClosed (MvPolynomial σ F)]
    (z : I → B) (b : Module.Basis ι K L) (w : ι → B)
    (hw : ∀ i, algebraMap B L (w i) = b i)
    (A : Matrix ι ι (MvPolynomial σ F))
    (hA : (algebraMap (MvPolynomial σ F) K).mapMatrix A = Algebra.traceMatrix K b) :
    Function.Surjective (localizedGenerators σ F w (algebraMap (MvPolynomial σ F) B A.det)) ∧
    SectionBounds F z (fun i => algebraMap (MvPolynomial σ F) B (X i)) w
      (algebraMap (MvPolynomial σ F) B A.det) := by
  refine ⟨localizedGenerators_surjective b w hw A hA, ?_⟩
  intro _
  obtain ⟨D,d,P,Q,h⟩ := estimate_on_chart z b w hw A hA
  exact ⟨D,d,P,Q,h⟩

end Q484.Projection
