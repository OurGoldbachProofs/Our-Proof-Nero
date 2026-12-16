import Q484.Curve.WeilTraceGalois
import Q484.Curve.WeilMorphismDescent
import Q484.Curve.WeilMonHom
import Q484.Curve.WeilEmbeddingData

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "Emb" => (DescentField →ₐ[ℚ] Ω)

/-- Addition on the split factors descends to a group morphism over the rationals. -/
theorem weil_trace_exists (W E : AbelianVariety ℚ)
    (u : Emb → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))
    (hu : ∀ j, IsMonHom (u j))
    (hs : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Emb),
      baseGaloisMap W Ω σ ≫ (u (σ.toAlgHom.comp j)).left = (u j).left ≫ baseGaloisMap E Ω σ) :
    ∃ f : W.variety ⟶ E.variety, IsMonHom f ∧
      (Over.pullback (fieldSpecMap ℚ Ω)).map f = ∏ j, u j := by
  let p := fun j : Fin 5 => u (algebraicFive j)
  letI : ∀ j, IsMonHom (p j) := fun j => hu _
  have hp (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5) :
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).left = (p j).left ≫ baseGaloisMap E Ω σ := by
    unfold p
    rw [absoluteFiveApply]
    exact hs σ (algebraicFive j)
  obtain ⟨f,hf⟩ := weil_morphism_descent W E (∏ j, p j) (weilTraceGalois W E p hp)
  refine ⟨f,weilMonHom W E f ?_,hf.trans (Fintype.prod_equiv algebraicFive p u (fun _ => rfl))⟩
  rw [hf]
  exact weilTraceIsMonHom W E p

end
end Q484.Curve
