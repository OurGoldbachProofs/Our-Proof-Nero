import Q473Plus.WordBaseChange
import Q473.DepthBridge.GeometricDimension
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge AlgebraicGeometry
variable {K : Type} [Field K]

theorem word_dimension (A : AbelianVariety K)
    (E : IntermediateField K (AlgebraicClosure K)) [FiniteDimensional K E] :
    ∃ P : PullbackModel A (baseSpecMap E), P.variety.dim = A.dim := by
  have hi : IsIntegralHom (baseSpecMap E) := by
    change IsIntegralHom (Spec.map (CommRingCat.ofHom (algebraMap K E)))
    apply IsIntegralHom.SpecMap_iff.mpr
    change (algebraMap K E).IsIntegral
    exact algebraMap_isIntegral_iff.mpr inferInstance
  have hs : Surjective (baseSpecMap E) := by
    refine ⟨fun y => ⟨(show PrimeSpectrum E from ⟨⊥, inferInstance⟩), ?_⟩⟩
    exact Subsingleton.elim (α := PrimeSpectrum K) _ _
  exact @exists_integral_pullback K E _ _ A (baseSpecMap E) hi hs
end Q473Plus
