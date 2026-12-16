import Q484.Geometry.Abelian

open CategoryTheory Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Rank

/-- Image of rational group scheme endomorphisms acting on K-points. -/
noncomputable def endRing (A : AbelianVariety ℚ) (K : Type) [Field K] [Algebra ℚ K] :
    Subring (AddMonoid.End (A.pointsOver K)) where
  carrier := {u | ∃ f : A.variety ⟶ A.variety, IsMonHom f ∧
    ∀ x : A.pointsOver K, u x = Additive.ofMul (x.toMul ≫ f)}
  zero_mem' := by
    refine ⟨1, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.one_def]
      infer_instance
    · exact congrArg Additive.ofMul (MonObj.comp_one (M := A.variety) x.toMul).symm
  one_mem' := by
    exact ⟨𝟙 _, inferInstance, fun x => congrArg Additive.ofMul (Category.comp_id x.toMul).symm⟩
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f * g, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.mul_def]
      infer_instance
    · change u x + v x = _
      rw [hu, hv, MonObj.comp_mul]
      rfl
  neg_mem' := by
    rintro u ⟨f, hf, hu⟩
    refine ⟨f⁻¹, inferInstance, fun x => ?_⟩
    change -(u x) = _
    rw [hu, GrpObj.comp_inv]
    rfl
  mul_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨g ≫ f, inferInstance, fun x => ?_⟩
    change u (v x) = _
    rw [hu, hv]
    exact congrArg Additive.ofMul (Category.assoc x.toMul g f)

end Q484.Rank
