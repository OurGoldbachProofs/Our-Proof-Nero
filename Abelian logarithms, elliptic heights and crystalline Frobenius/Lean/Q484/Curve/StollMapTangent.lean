import Q484.Spread.ChartDual
import Q484.Local.InvariantBase
import Q484.Rank.LieDimension

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Spread Q484.Local Q484.Rank
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
attribute [local instance] Lie.localAlgebra Lie.scalarModule Lie.scalarComm

variable {k : Type} [Field k] {n : ℕ} (C : Over (Spec (.of k)))

private theorem stollPushGerm (Y : Over (Spec (.of k))) (F : C ⟶ Y)
    (x : fieldSource k ⟶ C) (y : fieldSource k ⟶ Y) (h : x ≫ F = y)
    (v : lieSpace C x) (chart : RegularChart Y y (Fin n))
    (mem : pointSupport C x ∈ F.left ⁻¹ᵁ chart.U) :
    ∃ w : lieSpace Y y, invariantTangent w = invariantTangent v ≫ F ∧
      ∀ i, Lie.eval Y y w (chart.germ i) =
        Lie.eval C x v (C.left.presheaf.germ (F.left ⁻¹ᵁ chart.U) (pointSupport C x) mem
          (F.left.appLE chart.U (F.left ⁻¹ᵁ chart.U) le_rfl (chart.coord i))) := by
  subst y
  have hp : ∃ w : lieSpace Y (x ≫ F), tangentPoint w = tangentPoint v ≫ F.left := by
    apply tangentPoint_exists
    · rw [← Category.assoc, tangentPoint_zero]
      rfl
    · rw [Category.assoc, Over.w F]
      exact tangentPoint_base v
  obtain ⟨w, hw⟩ := hp
  refine ⟨w, Over.OverMorphism.ext hw, ?_⟩
  intro i
  have ht : Spec.map (CommRingCat.ofHom (lieDualPoint w)) ≫
      Y.left.fromSpecStalk (pointSupport Y (x ≫ F)) =
      Spec.map (F.left.stalkMap (pointSupport C x) ≫ CommRingCat.ofHom (lieDualPoint v)) ≫
        Y.left.fromSpecStalk (pointSupport Y (x ≫ F)) := by
    erw [Spec.map_comp, Category.assoc]
    refine hw.trans ?_
    unfold tangentPoint
    rw [Category.assoc]
    exact congrArg (fun g => Spec.map (CommRingCat.ofHom (lieDualPoint v)) ≫ g)
      (Scheme.SpecMap_stalkMap_fromSpecStalk F.left (x := pointSupport C x)).symm
  have hh := Spec.map_injective
    ((cancel_mono (Y.left.fromSpecStalk (pointSupport Y (x ≫ F)))).mp ht)
  have he : Lie.eval Y (x ≫ F) w (chart.germ i) =
      Lie.eval C x v (F.left.stalkMap (pointSupport C x) (chart.germ i)) :=
    congrArg (fun g : Lie.localRing Y (x ≫ F) ⟶ CommRingCat.of (DualNumber k) =>
      (g (chart.germ i)).snd) hh
  refine he.trans ?_
  rw [Scheme.Hom.appLE_eq_app]
  exact congrArg (Lie.eval C x v)
    (F.left.germ_stalkMap_apply chart.U (pointSupport C x) mem (chart.coord i))

variable (A : AbelianVariety k) (F : C ⟶ A.variety) (x : fieldSource k ⟶ C)
    (h : x ≫ F = A.origin)

theorem stollMapTangentMem (h : x ≫ F = A.origin) (chart : A.parameters (Fin n)) :
    pointSupport C x ∈ F.left ⁻¹ᵁ chart.U := by
  change pointSupport A.variety (x ≫ F) ∈ chart.U
  rw [h]
  exact chart.he

theorem stollMapTangent (v : lieSpace C x) (chart : A.parameters (Fin n))
    (good : A.goodParameters chart) :
    ∃ w : Fin n → k, invariantTangent ((lieParameterEquiv A chart good).symm w) =
      invariantTangent v ≫ F ∧ ∀ i, w i = Lie.eval C x v
        (C.left.presheaf.germ (F.left ⁻¹ᵁ chart.U) (pointSupport C x)
          (stollMapTangentMem C A F x h chart)
          (F.left.appLE chart.U (F.left ⁻¹ᵁ chart.U) le_rfl (chart.coord i))) := by
  obtain ⟨w, hw, he⟩ := stollPushGerm C A.variety F x A.origin h v chart
    (stollMapTangentMem C A F x h chart)
  refine ⟨lieParameterEquiv A chart good w, ?_, he⟩
  rw [LinearEquiv.symm_apply_apply]
  exact hw

end
end Q484.Curve
