import Q484.Local.GeometricCounts
import Q484.Local.ReceivingLabels
import Q484.Local.SinglePowerCount

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Division Q484.Projection.ProjectiveChart
open Q484.TangentBase
open scoped CategoryTheory.MonObj Classical

namespace Q484.Local

/-- Both the dimension exponent and the counting constant are shared by
all extensions of all ground embeddings into the receiving field. -/
theorem geometricLabels {K L P : Type} [Field K] [NumberField K]
    [NormedField L] [CharZero L] [IsAlgClosed L] [Finite P]
    (count : powerTorsionSource K L) (A : AbelianVariety K)
    (f : A.variety.left ⟶ space P K) [IsClosedImmersion f]
    (c : P) (hn : Nonempty (f ⁻¹ᵁ U K c)) (g : ℕ) (hg : 0 < g)
    (hdim : Module.finrank K (lieSpace A.variety A.origin) = g) :
    ∃ C : ℕ, ∀ [Algebra K L],
      Module.finrank L (lieSpace (ambientBase A.variety L) (baseOrigin L A.origin)) = g ∧
      ∀ (N : ℕ) [NeZero N], ∀ {D : Type} [Field D] [Algebra K D] (E : VectorExtension A)
        {I : Type} [Fintype I] (label : (I → ZMod N) →+ E.ambientPoints D)
        (σ : D →ₐ[K] L) (y : E.ambientPoints L),
      Function.Injective label → N • E.project (Over.mk (fieldSpecMap K L)) y = 0 →
      (Finset.univ.filter fun a => ¬ Main.inChart
        ((receivingTranslate E label σ y a).toMul.left ≫ f) c).card ≤ C * N^(2*(g-1)) := by
  obtain ⟨C,hC⟩ := receivingLabels (geometricCounts (closedTorsion_of_power count)) A f c hn g hg hdim
  refine ⟨C, ?_⟩
  intro alg
  refine ⟨(lieBaseDimension L A.origin).trans hdim, ?_⟩
  intro N inst D _ _ E I _ label σ y hi hy
  exact hC N E label σ y hi hy

end Q484.Local
