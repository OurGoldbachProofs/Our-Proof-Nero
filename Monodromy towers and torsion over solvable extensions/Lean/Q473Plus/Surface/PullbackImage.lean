import Q473Plus.Surface.Transfer
import Q473Plus.Surface.ClosureBack
import Q473.DepthBridge.ChangeEnds
import Q473.Main.SolvableExtensions

noncomputable section
open CategoryTheory AlgebraicGeometry
namespace Q473Plus.Surface
open Q473.Main Q473.Variety Q473.DepthBridge Q473.PrimeBridge Q473.Fields

variable {K : Type} [Field K] (F : IntermediateField K (AlgebraicClosure K))
    {A : AbelianVariety K} (B : PullbackModel A (baseSpecMap F))

theorem moment_action (σ : Field.absoluteGaloisGroup ↥F) (τ : Field.absoluteGaloisGroup K)
    (he : (closureIso F).hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
      specAction τ ≫ (closureIso F).hom) (x : B.variety.Points) :
    B.geometricPoints (closureIso F) (σ • x) = τ • B.geometricPoints (closureIso F) x := by
  let e : geometricSpec K ≅ (Over.map (baseSpecMap F)).obj (geometricSpec ↥F) := closureIso F
  change A.restrict e.hom (B.eval _ (B.variety.restrict (specAction σ) x)) =
    A.restrict (specAction τ) (A.restrict e.hom (B.eval _ x))
  have he' : e.hom ≫ (Over.map (baseSpecMap F)).map (specAction σ) =
      specAction τ ≫ e.hom := he
  rw [B.natural, ← A.restrict_comp, ← A.restrict_comp, he']

theorem pullback_image {p : ℕ} [Fact p.Prime] (C : LayerCoordinates p (Fin 4) A.Points) :
    (LayerCoordinates.representation (Gal ↥F)
      (transferred (B.geometricPoints (closureIso F)) C)).range =
      F.fixingSubgroup.map (LayerCoordinates.representation (Gal K) C) := by
  apply transferred_image
  · intro σ
    obtain ⟨τ,hτ,he⟩ := closureIso_action F σ
    exact ⟨τ,hτ,moment_action F B σ τ he⟩
  · intro τ hτ
    obtain ⟨σ,he⟩ := closure_action_back F τ hτ
    exact ⟨σ,moment_action F B σ τ he⟩

end Q473Plus.Surface
