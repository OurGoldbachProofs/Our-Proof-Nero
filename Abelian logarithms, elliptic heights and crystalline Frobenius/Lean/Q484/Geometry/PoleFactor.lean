import Q484.Geometry.PolePoint
import Q484.Geometry.Universal

open CategoryTheory AlgebraicGeometry
namespace Q484.Geometry
noncomputable section

variable {K : Type} [Field K] {A : AbelianVariety K} {T : Over (Spec (.of K))}
    (h : Γ(T.left, ⊤)) (f : T ⟶ A.variety) (U : A.variety.left.Opens)
    (hU : T.left.basicOpen h ≤ f.left ⁻¹ᵁ U)

include hU in
private theorem poleFactor_range :
    Set.range ((T.left.basicOpen h).ι ≫ f.left) ⊆ Set.range U.ι := by
  rw [U.range_ι]
  rintro _ ⟨x, rfl⟩
  have hx : (T.left.basicOpen h).ι x ∈ T.left.basicOpen h := x.property
  exact hU hx

def poleFactor : (poleOpen (T := T) h).left ⟶ U.toScheme :=
  IsOpenImmersion.lift U.ι ((T.left.basicOpen h).ι ≫ f.left)
    (poleFactor_range h f U hU)

theorem poleFactor_fac :
    poleFactor h f U hU ≫ U.ι = (T.left.basicOpen h).ι ≫ f.left :=
  IsOpenImmersion.lift_fac U.ι _ (poleFactor_range h f U hU)

namespace VectorExtension
variable (E : VectorExtension A) (s : U.toScheme ⟶ E.total.left)
    (hs : s ≫ E.projection.left = U.ι)

def poleSection : poleOpen (T := T) h ⟶ E.total :=
  Over.homMk (poleFactor h f U hU ≫ s) (by
    change (poleFactor h f U hU ≫ s) ≫ E.total.hom = (T.left.basicOpen h).ι ≫ T.hom
    rw [← Over.w E.projection, ← Category.assoc, Category.assoc (poleFactor h f U hU) s,
      hs, poleFactor_fac, Category.assoc, Over.w f])

theorem poleSection_left :
    (E.poleSection h f U hU s hs).left = poleFactor h f U hU ≫ s := rfl

theorem poleSection_project :
    E.poleSection h f U hU s hs ≫ E.projection = poleInclusion (T := T) h ≫ f := by
  apply Over.OverMorphism.ext
  change (poleFactor h f U hU ≫ s) ≫ E.projection.left =
    (T.left.basicOpen h).ι ≫ f.left
  rw [Category.assoc, hs, poleFactor_fac]

end VectorExtension
end
end Q484.Geometry
