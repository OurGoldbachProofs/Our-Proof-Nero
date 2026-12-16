import Q484.Spread.Sections
import Q484.Spread.TowerMorphism
import Q484.Spread.Chart

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
namespace Q484.Spread.Tower
set_option backward.isDefEq.respectTransparency false
set_option backward.defeqAttrib.useBackward true
set_option maxHeartbeats 1200000
variable {F K : Type} [Field F] [Field K] [Algebra F K] [Algebra.IsAlgebraic F K]
    {X Y : Scheme} (f : X ⟶ Spec (.of F))
    (e : Y ≅ pullback (fieldSpecMap F K) f) {ρ : Type} [Finite ρ]

theorem finiteSections (z : Y) (U : Y.Opens) (hz : z ∈ U) (s : ρ → Γ(Y, U)) :
    ∃ E : IntermediateField F K, FiniteDimensional F E ∧
      ∃ V : (pullback (fieldSpecMap F E) f).Opens, IsAffineOpen V ∧
        (e.hom ≫ projection F K f E) z ∈ V ∧
        ∃ (h : (e.hom ≫ projection F K f E) ⁻¹ᵁ V ≤ U)
          (t : ρ → Γ(pullback (fieldSpecMap F E) f, V)),
          ∀ a, (e.hom ≫ projection F K f E).app V (t a) =
            Y.presheaf.map (homOfLE h).op (s a) := by
  let D := modelTower (diagram F K) (structureMap F K) f
  let c := modelCone (diagram F K) (structureMap F K) (cone F K)
    (fieldSpecMap F K) (compatibility F K) f
  let hc : IsLimit c := modelLimit (diagram F K) (structureMap F K) (cone F K)
    (limit F K) (fieldSpecMap F K) (compatibility F K) f
  have ha (i : (Stage F K)ᵒᵖ) : IsAffineHom ((structureMap F K).app i) := by
    change IsAffineHom (fieldSpecMap F i.unop.val)
    exact isAffineHom_of_isAffine _
  have hm {i j : (Stage F K)ᵒᵖ} (g : i ⟶ j) : IsAffineHom (D.map g) := by
    have h : D.map g ≫ pullback.snd ((structureMap F K).app j) f =
        pullback.snd ((structureMap F K).app i) f := pullback.lift_snd _ _ _
    have : IsAffineHom (D.map g ≫ pullback.snd ((structureMap F K).app j) f) := by
      rw [h]
      exact MorphismProperty.pullback_snd _ _ (ha i)
    exact IsAffineHom.of_comp _ (pullback.snd ((structureMap F K).app j) f)
  let hc' : IsLimit (c.extend e.hom) := IsLimit.ofIsoLimit hc (c.extendIso e.symm)
  obtain ⟨i, V, hV, hzV, h, t, ht⟩ := descendSections D _ hc' z U hz s
  exact ⟨i.unop.val, i.unop.property, V, hV, hzV, h, t, ht⟩

end Q484.Spread.Tower
