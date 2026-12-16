import Q484.Curve.ModelConjugate
import Q484.Curve.PositivePoints
import Q484.Spread.ChartDual

namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local Q484.Spread Q484.Rank
open scoped CategoryTheory.MonObj
noncomputable section
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
variable {k F : Type} [Field k] [Field F] [Algebra k F]
  (A : AbelianVariety F) (B : AbelianVariety k)
  (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom]
  (σ : F ≃ₐ[k] F)

def sigmaDualRing : DualNumber F →+* DualNumber F where
  toFun a := (σ a.fst, σ a.snd)
  map_zero' := TrivSqZeroExt.ext (map_zero σ) (map_zero σ)
  map_one' := TrivSqZeroExt.ext (map_one σ) (map_zero σ)
  map_add' a b := TrivSqZeroExt.ext (map_add σ _ _) (map_add σ _ _)
  map_mul' a b := by
    refine TrivSqZeroExt.ext (map_mul σ _ _) ?_
    change σ (a.fst * b.snd + a.snd * b.fst) = σ a.fst * σ b.snd + σ a.snd * σ b.fst
    rw [map_add,map_mul,map_mul]

def sigmaDual := Spec.map (CommRingCat.ofHom (sigmaDualRing σ))

theorem sigmaDual_inv : sigmaDual σ⁻¹ ≫ sigmaDual σ = 𝟙 _ := by
  unfold sigmaDual
  rw [← Spec.map_comp,← Spec.map_id]
  apply congrArg Spec.map
  apply ConcreteCategory.hom_ext
  intro a
  exact TrivSqZeroExt.ext (σ.symm_apply_apply a.fst) (σ.symm_apply_apply a.snd)

theorem sigmaArrow_inv : (galoisArrow σ).left ≫ (galoisArrow σ⁻¹).left = 𝟙 _ := by
  change (galoisArrow σ ≫ galoisArrow σ⁻¹).left = _
  rw [← galoisArrow_mul,mul_inv_cancel,galoisArrow_one]
  rfl

include iso in
theorem sigmaTwist_origin :
    (galoisArrow σ).left ≫ A.origin.left ≫ modelTwist A B iso σ = A.origin.left := by
  letI := modelAction A B iso
  have h := modelTwist_point A B iso σ (0 : A.points)
  rw [smul_zero] at h
  exact h.symm

theorem sigmaTwist_tangent (v : lieSpace A.variety A.origin) :
    ∃ w : lieSpace A.variety A.origin,
      tangentPoint w = sigmaDual σ ≫ tangentPoint v ≫ modelTwist A B iso σ := by
  apply tangentPoint_exists
  · have hz : dualZeroSection F ≫ sigmaDual σ =
        (galoisArrow σ).left ≫ dualZeroSection F := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp,← Spec.map_comp]
      rfl
    rw [← Category.assoc,hz,Category.assoc,← Category.assoc (dualZeroSection F),
      tangentPoint_zero,sigmaTwist_origin]
  · have hb : sigmaDual σ ≫ dualProjection F = dualProjection F ≫ (galoisArrow σ).left := by
      change Spec.map _ ≫ Spec.map _ = Spec.map _ ≫ Spec.map _
      rw [← Spec.map_comp,← Spec.map_comp]
      apply congrArg Spec.map
      ext a
      · rfl
      · exact map_zero σ
    rw [Category.assoc,Category.assoc,modelTwist_base,← Category.assoc (tangentPoint v),
      tangentPoint_base]
    change sigmaDual σ ≫ dualProjection F ≫ (galoisArrow σ⁻¹).left = _
    rw [← Category.assoc,hb,Category.assoc,sigmaArrow_inv]
    exact Category.comp_id (dualProjection F)

variable [IsAlgClosed F]
private theorem sigmaTwist_ext (f g : A.variety.left ⟶ A.variety.left)
    (hb : f ≫ A.variety.hom = g ≫ A.variety.hom)
    (h : ∀ x : A.points, x.toMul.left ≫ f = x.toMul.left ≫ g) : f = g := by
  have : AlgebraicGeometry.IsReduced A.variety.left := reduced_smooth_scheme A.variety.hom
  have hd : IsDominant (equalizer.ι f g) := by
    refine ⟨(denseRange_pointSupport A.variety).mono ?_⟩
    rintro _ ⟨y,rfl⟩
    have he : y.left ≫ f = y.left ≫ g := h (Additive.ofMul y)
    refine ⟨equalizer.lift y.left he (⊥ : PrimeSpectrum F), ?_⟩
    exact congrArg (fun q : Spec (.of F) ⟶ A.variety.left =>
      q (⊥ : PrimeSpectrum F)) (equalizer.lift_ι y.left he)
  exact ext_of_isDominant_of_isSeparated A.variety.hom hb (equalizer.ι f g) (equalizer.condition _ _)

theorem sigmaTwist_inv : modelTwist A B iso σ ≫ modelTwist A B iso σ⁻¹ = 𝟙 _ := by
  letI := modelAction A B iso
  apply sigmaTwist_ext A
  · rw [Category.assoc,modelTwist_base,← Category.assoc,modelTwist_base,Category.assoc,
      sigmaArrow_inv,Category.id_comp]
    exact Category.comp_id A.variety.hom
  intro x
  have h := modelTwist_point A B iso σ⁻¹ (σ • x)
  rw [inv_smul_smul,modelTwist_point A B iso σ x] at h
  simp only [Category.assoc] at h
  have e := sigmaArrow_inv σ⁻¹
  rw [inv_inv] at e
  rw [← Category.assoc,e,Category.id_comp] at h
  rw [Category.comp_id]
  exact h.symm

theorem sigmaTwist_comm (f g : A.variety ⟶ A.variety) [IsMonHom f] [IsMonHom g]
    (h : letI := modelAction A B iso
         mapPoints A A g = conjugateAdd σ (mapPoints A A f)) :
    f.left ≫ modelTwist A B iso σ = modelTwist A B iso σ ≫ g.left := by
  letI := modelAction A B iso
  apply sigmaTwist_ext A
  · rw [Category.assoc,modelTwist_base,← Category.assoc,Over.w,Category.assoc,Over.w,modelTwist_base]
  intro x
  have he : mapPoints A A g (σ • x) = σ • mapPoints A A f x := by
    rw [h]
    change σ • mapPoints A A f (σ⁻¹ • σ • x) = _
    rw [inv_smul_smul]
  have hh := congrArg (fun y : A.points => y.toMul.left) he
  change (σ • x).toMul.left ≫ g.left = (σ • mapPoints A A f x).toMul.left at hh
  rw [modelTwist_point A B iso σ x,modelTwist_point A B iso σ (mapPoints A A f x)] at hh
  change ((galoisArrow σ).left ≫ x.toMul.left ≫ modelTwist A B iso σ) ≫ g.left =
    (galoisArrow σ).left ≫ (x.toMul.left ≫ f.left) ≫ modelTwist A B iso σ at hh
  have hh' := congrArg (fun q => (galoisArrow σ⁻¹).left ≫ q) hh
  simp only [Category.assoc] at hh'
  have e := sigmaArrow_inv σ⁻¹
  rw [inv_inv] at e
  rw [← Category.assoc,e,Category.id_comp,← Category.assoc (galoisArrow σ⁻¹).left,
    e,Category.id_comp] at hh'
  exact hh'.symm

end
end Q484.Curve
