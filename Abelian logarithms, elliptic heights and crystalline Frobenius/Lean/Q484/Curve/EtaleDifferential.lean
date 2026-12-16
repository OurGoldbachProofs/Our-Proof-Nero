import Q484.Curve.HighQuotient
import Q484.Rank.ComplementMultiple
import Q484.Local.InvariantBase

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open CategoryTheory.CartesianMonoidalCategory CategoryTheory.MonoidalCategory
open scoped CategoryTheory.MonObj
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {K : Type} [Field K]

theorem tangent_lift_add (A : AbelianVariety K)
    (x y : lieSpace A.variety A.origin) :
    invariantTangent (x+y) = invariantTangent x * invariantTangent y := by
  let P := A.variety ⊗ A.variety
  let b : fieldSource K ⟶ P := lift A.origin A.origin
  have zero : invariantTangent (0 : lieSpace A.variety A.origin) = 1 := by
    apply Over.OverMorphism.ext
    exact tangentPoint_zero_vector A
  have rep (v w : lieSpace A.variety A.origin) :
      ∃ t : lieSpace P b, invariantTangent t = lift (invariantTangent v) (invariantTangent w) := by
    let z : dualFieldSource K ⟶ P := lift (invariantTangent v) (invariantTangent w)
    have hz : dualFieldZero K ≫ z = b := by
      unfold z b
      rw [comp_lift,show dualFieldZero K ≫ invariantTangent v = A.origin from
        Over.OverMorphism.ext (tangentPoint_zero v),show dualFieldZero K ≫ invariantTangent w = A.origin from
        Over.OverMorphism.ext (tangentPoint_zero w)]
    obtain ⟨t,ht⟩ := tangentPoint_exists (A := P) (e := b) z.left
      (congrArg (fun q : fieldSource K ⟶ P => q.left) hz) (Over.w z)
    exact ⟨t,Over.OverMorphism.ext ht⟩
  obtain ⟨u,hu⟩ := rep x 0
  obtain ⟨v,hv⟩ := rep 0 y
  have add (f : P ⟶ A.variety) (hf : b ≫ f = A.origin)
      (s t : lieSpace A.variety A.origin)
      (hs : invariantTangent u ≫ f = invariantTangent s)
      (ht : invariantTangent v ≫ f = invariantTangent t) :
      invariantTangent (u+v) ≫ f = invariantTangent (s+t) := by
    let d := TraceTangent.tangentProjection A.variety P A.origin b f hf
    have h (w : lieSpace P b) : invariantTangent w ≫ f = invariantTangent (d w) :=
      Over.OverMorphism.ext (TraceTangent.projected_exists A.variety P A.origin b f hf w).choose_spec.symm
    have inj : Function.Injective (invariantTangent (A := A.variety) (e := A.origin)) :=
      fun _ _ e => tangentPoint_injective (congrArg (fun a : dualFieldSource K ⟶ A.variety => a.left) e)
    rw [h,map_add,inj ((h u).symm.trans hs),inj ((h v).symm.trans ht)]
  have h₁ := add (fst _ _) (by simp [b]) x 0 (by rw [hu,lift_fst]) (by rw [hv,lift_fst])
  have h₂ := add (snd _ _) (by simp [b]) 0 y (by rw [hu,lift_snd]) (by rw [hv,lift_snd])
  rw [add_zero] at h₁
  rw [zero_add] at h₂
  have h₃ := add (fst A.variety A.variety * snd A.variety A.variety)
    (by rw [MonObj.comp_mul]; change (_ * _ : fieldSource K ⟶ A.variety) = A.origin; unfold b; rw [lift_fst,lift_snd]; exact one_mul _) x y
    (by rw [MonObj.comp_mul,hu,lift_fst,lift_snd,zero,mul_one])
    (by rw [MonObj.comp_mul,hv,lift_fst,lift_snd,zero,one_mul])
  rw [MonObj.comp_mul,h₁,h₂] at h₃
  exact h₃.symm


private theorem differential_multiple (A P : AbelianVariety K) (f : A.variety ⟶ P.variety)
    [IsMonHom f] (g : P.variety ⟶ A.variety) [IsMonHom g] (m : ℤ)
    (h : f ≫ g = A.multiplication m) (v : lieSpace A.variety A.origin) :
    factorDifferential A P g (factorDifferential P A f v) = m • v := by
  let t : lieSpace A.variety A.origin →+ schemePoints A.variety (dualFieldSource K) :=
    { toFun := fun z => Additive.ofMul (invariantTangent z)
      map_zero' := congrArg Additive.ofMul (Over.OverMorphism.ext (tangentPoint_zero_vector A) :
        invariantTangent (0 : lieSpace A.variety A.origin) = 1)
      map_add' := fun x y => congrArg Additive.ofMul (tangent_lift_add A x y) }
  have a : invariantTangent (factorDifferential P A f v) = invariantTangent v ≫ f :=
    Over.OverMorphism.ext (TraceTangent.projected_exists P.variety A.variety P.origin A.origin f
      (MonObj.one_comp (X := fieldSource K) f) v).choose_spec
  have b : invariantTangent (factorDifferential A P g (factorDifferential P A f v)) =
      invariantTangent (factorDifferential P A f v) ≫ g :=
    Over.OverMorphism.ext (TraceTangent.projected_exists A.variety P.variety A.origin P.origin g
      (MonObj.one_comp (X := fieldSource K) g) _).choose_spec
  rw [a,Category.assoc,h,show invariantTangent v ≫ A.multiplication m = (m • t v).toMul from
    A.multiplication_apply m (t v),← map_zsmul] at b
  exact tangentPoint_injective (congrArg (fun z : dualFieldSource K ⟶ A.variety => z.left) b)

theorem etale_differential_bijective [CharZero K] [IsAlgClosed K]
    (A P : AbelianVariety K) (f : A.variety ⟶ P.variety) [IsMonHom f]
    [IsFinite f.left] [Surjective f.left] [Etale f.left] :
    Function.Bijective (factorDifferential P A f) := by
  obtain ⟨g,m,hg,hm,h⟩ := etale_inverse_multiple A P f
  have h' : g ≫ f = P.multiplication m := by
    apply Over.OverMorphism.ext
    have : EffectiveEpi f.left := by infer_instance
    apply (cancel_epi f.left).mp
    have e : f ≫ g ≫ f = f ≫ P.multiplication m := by
      rw [← Category.assoc,h]
      let u := mapPoints A P f
      have z : (A.multiplication m) ≫ f = (m • Additive.ofMul f).toMul := by
        change ((m • Additive.ofMul (𝟙 A.variety)).toMul ≫ f) = _
        let l : schemePoints A.variety A.variety →+ schemePoints P.variety A.variety :=
          { toFun := fun x => Additive.ofMul (x.toMul ≫ f)
            map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := A.variety) f)
            map_add' := fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul f) }
        have le : l (Additive.ofMul (𝟙 A.variety)) = Additive.ofMul f :=
          congrArg Additive.ofMul (Category.id_comp f)
        exact congrArg Additive.toMul ((map_zsmul l m (Additive.ofMul (𝟙 A.variety))).trans
          (congrArg (fun x => m • x) le))
      exact z.trans (P.multiplication_apply m (Additive.ofMul f)).symm
    exact congrArg (fun z : A.variety ⟶ P.variety => z.left) e
  constructor
  · intro v w hv
    have e := congrArg (factorDifferential A P g) hv
    rw [differential_multiple A P f g m h,differential_multiple A P f g m h,
      ← Int.cast_smul_eq_zsmul K,← Int.cast_smul_eq_zsmul K] at e
    exact smul_right_injective _ (Int.cast_ne_zero.mpr hm : (m : K) ≠ 0) e
  · intro v
    refine ⟨(m : K)⁻¹ • factorDifferential A P g v,?_⟩
    rw [map_smul,differential_multiple P A g f m h',← Int.cast_smul_eq_zsmul K,
      inv_smul_smul₀ (Int.cast_ne_zero.mpr hm)]

end
end Q484.Curve
