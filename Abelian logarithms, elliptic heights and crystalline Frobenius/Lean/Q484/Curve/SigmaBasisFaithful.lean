import Q484.Curve.SigmaBasisDifferential
import Q484.Curve.DifferentialInverse
import Q484.Curve.StollPolarImage
import Q484.Curve.LogSpanActual
import Q484.Curve.FieldEndRepresentation
import Q484.Curve.QuotientEvaluation
import Q484.Curve.AugmentedIsogeny

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Rank Q484.Local Q484.Spread Module
open scoped CategoryTheory.MonObj TensorProduct Matrix
attribute [local instance] endRatAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000
set_option synthInstance.maxHeartbeats 230000

variable {F : Type} [Field F] [IsAlgClosed F] [CharZero F] [Algebra.IsAlgebraic ℚ F]
    (L : Type) [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra F L]
    (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L] (A : AbelianVariety F)

include L p in
theorem sigmaDifferentialZero (f : A.variety ⟶ A.variety) [IsMonHom f]
    (h : factorDifferential A A f = 0) : f = 1 := by
  obtain ⟨Y,π,i,mπ,mi,cl,ft,sur,e⟩ := stoll_image_factor A f
  subst f
  have hr := subgroup_cover L p A A Y π π (by
    intro y
    obtain ⟨x,rfl⟩ := quotient_points_surjective A Y π y
    exact ⟨x,0,by rw [map_zero,add_zero]⟩)
  rw [sup_idem] at hr
  have hs := LinearMap.range_eq_top.mp hr
  have hsub : Subsingleton (lieSpace Y.variety Y.origin) := by
    constructor
    intro v w
    obtain ⟨a,rfl⟩ := hs v
    obtain ⟨b,rfl⟩ := hs w
    apply tangentPoint_injective
    apply (cancel_mono i.left).mp
    have eq (x : lieSpace A.variety A.origin) :
        tangentPoint (factorDifferential Y A π x) ≫ i.left =
          tangentPoint (factorDifferential A A (π ≫ i) x) := by
      have hi := factorDifferential_point Y A i (factorDifferential Y A π x)
      rw [factorDifferential_comp A Y A π i]
      exact congrArg (fun z : dualFieldSource F ⟶ A.variety => z.left) hi.symm
    rw [eq,eq,h]
    rfl
  have mo : IsMonHom (1 : Y.variety ⟶ Y.variety) := by
    rw [CategoryTheory.Hom.one_def]
    infer_instance
  have et : Etale (1 : Y.variety ⟶ Y.variety).left :=
    differential_etale Y Y 1 ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun _ => ⟨0,Subsingleton.elim _ _⟩⟩
  obtain ⟨_,ho⟩ := augmented_isogeny Y Y 1
  have hz (y : Y.points) : y.toMul = 1 := by
    obtain ⟨z,rfl⟩ := quotient_points_surjective Y Y 1 y
    exact MonObj.comp_one (M := Y.variety) z.toMul
  apply positive_points_ext A
  intro x
  rw [← Category.assoc,show x.toMul ≫ π = 1 from hz (mapPoints A Y π x),
    MonObj.one_comp,MonObj.comp_one]

include L p in
theorem sigmaBasisFaithful {d : ℕ}
    (basis : Basis (Fin d) F (lieSpace A.variety A.origin))
    (ρ : (ℚ ⊗[ℤ] fieldEndRing A F) →ₐ[ℚ] Module.End F (Fin d → F))
    (deriv : ∀ f : A.variety ⟶ A.variety, ∀ [IsMonHom f],
      ρ (rationalTensor _ (fieldEnd A F f)) =
        Matrix.toLin' (LinearMap.toMatrix basis basis (factorDifferential A A f))) :
    Function.Injective ρ := by
  apply (injective_iff_map_eq_zero ρ).mpr
  intro x hx
  obtain ⟨n,hn,s,h⟩ := rationalTensor_denominator x
  obtain ⟨f,hf,rfl⟩ := fieldEnd_surjective A F s
  have hd := congrArg ρ h
  rw [map_zsmul,hx,smul_zero,deriv] at hd
  have hz : factorDifferential A A f = 0 := by
    apply (LinearMap.toMatrix basis basis).injective
    apply Matrix.toLin'.injective
    rw [map_zero,map_zero]
    exact hd.symm
  have he : fieldEnd A F f = 0 := by
    have ho := sigmaDifferentialZero L p A f hz
    apply Subtype.ext
    apply AddMonoidHom.ext
    intro y
    change Additive.ofMul (y.toMul ≫ f) = Additive.ofMul (1 : _ ⟶ A.variety)
    rw [ho,MonObj.comp_one]
  rw [he,map_zero,← Int.cast_smul_eq_zsmul ℚ] at h
  exact (smul_eq_zero.mp h).resolve_left (Int.cast_ne_zero.mpr hn)

end Q484.Curve
