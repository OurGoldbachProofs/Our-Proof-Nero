import Q484.Curve.GeometricEndDifferential

namespace Q484.Curve
open CategoryTheory Q484.Geometry Q484.Rank
open scoped CategoryTheory.MonObj TensorProduct
set_option synthInstance.maxHeartbeats 120000
set_option maxHeartbeats 2000000
variable {k F : Type} [Field k] [Field F] [Algebra k F] [IsAlgClosed F]
    (A : AbelianVariety F) (B : AbelianVariety k)
    (iso : A.variety ≅ ambientBase B.variety F) [IsMonHom iso.hom] [IsMonHom iso.inv]

theorem sigmaIntegralInclusion (ff : A.MilneFiniteFlat) :
    ∃ u : fieldEndRing B F →+* fieldEndRing A F,
    ∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
      u (fieldEnd B F f) = fieldEnd A F (fieldEndLift A B iso f) := by
  refine fieldEndRepresentation B F (fieldEndDivisible A B iso ff)
    (fun f _ => fieldEnd A F (fieldEndLift A B iso f)) ?_ ?_ ?_
  · apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ fieldEndLift A B iso (𝟙 _)) = x
    rw [fieldEndLift_id,Category.comp_id]
    rfl
  · intro f g _ _ _
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ fieldEndLift A B iso (f*g)) =
      Additive.ofMul (x.toMul ≫ fieldEndLift A B iso f) +
      Additive.ofMul (x.toMul ≫ fieldEndLift A B iso g)
    rw [fieldEndLift_mul, MonObj.comp_mul]
    rfl
  · intro f g _ _
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro x
    change Additive.ofMul (x.toMul ≫ fieldEndLift A B iso (g ≫ f)) =
      Additive.ofMul ((x.toMul ≫ fieldEndLift A B iso g) ≫ fieldEndLift A B iso f)
    rw [fieldEndLift_comp, Category.assoc]

theorem sigmaFieldInclusion [CharZero F] (ff : A.MilneFiniteFlat) :
    ∃ inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F),
    Function.Injective inc ∧ ∀ (f : B.variety ⟶ B.variety) [IsMonHom f],
      inc (rationalTensor _ (fieldEnd B F f)) =
        rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f)) := by
  obtain ⟨u,hu⟩ := sigmaIntegralInclusion A B iso ff
  let inc : (ℚ ⊗[ℤ] fieldEndRing B F) →ₐ[ℚ] (ℚ ⊗[ℤ] fieldEndRing A F) :=
    Algebra.TensorProduct.map (AlgHom.id ℚ ℚ) u.toIntAlgHom
  have hi (f : B.variety ⟶ B.variety) [IsMonHom f] :
      inc (rationalTensor _ (fieldEnd B F f)) =
        rationalTensor _ (fieldEnd A F (fieldEndLift A B iso f)) := by
    rw [← hu]
    change inc ((1 : ℚ) ⊗ₜ[ℤ] fieldEnd B F f) = _
    unfold inc
    rw [Algebra.TensorProduct.map_tmul]
    rfl
  refine ⟨inc, (injective_iff_map_eq_zero inc).mpr ?_,hi⟩
  intro x hx
  obtain ⟨a,ha,y,hy⟩ := rationalTensor_denominator x
  have hz := congrArg inc hy
  rw [map_zsmul,hx,smul_zero] at hz
  have he : y = 0 := by
    obtain ⟨f,hf,ef⟩ := fieldEnd_surjective B F y
    obtain ⟨g,hg,eg⟩ := fieldEnd_surjective B F 0
    have hfg : fieldEndLift A B iso f = fieldEndLift A B iso g := by
      apply fieldEndFaithful A F (geometricEndDivisible A ff)
      rw [← hi,← hi,ef,eg,map_zero,map_zero]
      exact hz.symm
    rw [← ef,← eg]
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro z
    obtain ⟨w,rfl⟩ := (modelPointEquiv A B iso).surjective z
    change Additive.ofMul ((modelPointEquiv A B iso w).toMul ≫ f) =
      Additive.ofMul ((modelPointEquiv A B iso w).toMul ≫ g)
    rw [← fieldEndLift_point,← fieldEndLift_point,hfg]
  rw [he,map_zero,← Int.cast_smul_eq_zsmul ℚ] at hy
  exact (smul_eq_zero.mp hy).resolve_left (by exact_mod_cast ha)

end Q484.Curve
