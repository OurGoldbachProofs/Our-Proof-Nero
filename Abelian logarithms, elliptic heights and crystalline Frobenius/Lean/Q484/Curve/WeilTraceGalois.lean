import Q484.Curve.WeilGalois
import Q484.Rank.BaseConjugation

namespace Q484.Curve
open Q484.Geometry Q484.Rank CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

variable (W E : AbelianVariety ℚ)
  (p : Fin 5 → (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω))

theorem weilTraceIsMonHom [∀ j, IsMonHom (p j)] : IsMonHom (∏ j, p j) := by
  have hm (s : Finset (Fin 5)) : IsMonHom (∏ j ∈ s, p j) := by
    induction s using Finset.induction_on with
    | empty =>
      rw [Finset.prod_empty, CategoryTheory.Hom.one_def]
      infer_instance
    | @insert j s hj ih =>
      rw [Finset.prod_insert hj, CategoryTheory.Hom.mul_def]
      infer_instance
  exact hm Finset.univ

/-- Forget the second projection by the base change adjunction. -/
private def traceForget :
    (ambientBase W.variety Ω ⟶ ambientBase E.variety Ω) →*
      (baseOver W Ω ⟶ E.variety) := by
  let e := (Over.mapPullbackAdj (fieldSpecMap ℚ Ω)).homEquiv
    (ambientBase W.variety Ω) E.variety
  refine { toFun := e.symm, map_one' := ?_, map_mul' := ?_ }
  · apply e.injective
    rw [Equiv.apply_symm_apply]
    simp only [e, Adjunction.homEquiv_apply, Functor.map_one, MonObj.comp_one]
  · intro a b
    have hm (u v : baseOver W Ω ⟶ E.variety) : e (u * v) = e u * e v := by
      simp only [e, Adjunction.homEquiv_apply, Functor.map_mul, MonObj.comp_mul]
    apply e.injective
    rw [Equiv.apply_symm_apply, hm, Equiv.apply_symm_apply, Equiv.apply_symm_apply]

private def tracePrecomp (σ : Ω ≃ₐ[ℚ] Ω) :
    (baseOver W Ω ⟶ E.variety) →* (baseOver W Ω ⟶ E.variety) where
  toFun u := baseConjugation W Ω σ⁻¹ ≫ u
  map_one' := MonObj.comp_one _
  map_mul' a b := MonObj.comp_mul _ a b

theorem weilTraceGalois
    (h : ∀ (σ : Ω ≃ₐ[ℚ] Ω) (j : Fin 5),
      baseGaloisMap W Ω σ ≫ (p (absoluteFive σ j)).left =
        (p j).left ≫ baseGaloisMap E Ω σ)
    (σ : Ω ≃ₐ[ℚ] Ω) :
    baseGaloisMap W Ω σ ≫ (∏ j, p j).left =
      (∏ j, p j).left ≫ baseGaloisMap E Ω σ := by
  have hc : (baseConjugation W Ω σ⁻¹).left = baseGaloisMap W Ω σ := by
    change baseGaloisMap W Ω (σ⁻¹)⁻¹ = _
    rw [inv_inv]
  have hf (j : Fin 5) :
      tracePrecomp W E σ (traceForget W E (p (absoluteFive σ j))) =
        traceForget W E (p j) := by
    apply Over.OverMorphism.ext
    change (baseConjugation W Ω σ⁻¹).left ≫ (p (absoluteFive σ j)).left ≫
        pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      (p j).left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω)
    rw [hc, ← Category.assoc, h, Category.assoc]
    simp only [baseGaloisMap, pullback.lift_fst]
  have ht : tracePrecomp W E σ (traceForget W E (∏ j, p j)) =
      traceForget W E (∏ j, p j) := by
    conv_lhs => rw [← Equiv.prod_comp (absoluteFive σ) p]
    rw [map_prod, map_prod, map_prod]
    exact Finset.prod_congr rfl (fun j _ => hf j)
  apply pullback.hom_ext
  · have he := congrArg (fun u : baseOver W Ω ⟶ E.variety => u.left) ht
    change (baseConjugation W Ω σ⁻¹).left ≫ (∏ j, p j).left ≫
        pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) =
      (∏ j, p j).left ≫ pullback.fst E.variety.hom (fieldSpecMap ℚ Ω) at he
    rw [hc] at he
    rw [Category.assoc, Category.assoc, he]
    simp only [baseGaloisMap, pullback.lift_fst]
  · have hw : (∏ j, p j).left ≫ pullback.snd E.variety.hom (fieldSpecMap ℚ Ω) =
        pullback.snd W.variety.hom (fieldSpecMap ℚ Ω) := Over.w _
    rw [Category.assoc, hw, Category.assoc]
    simp only [baseGaloisMap, pullback.lift_snd, ← Category.assoc, hw]

end
end Q484.Curve
