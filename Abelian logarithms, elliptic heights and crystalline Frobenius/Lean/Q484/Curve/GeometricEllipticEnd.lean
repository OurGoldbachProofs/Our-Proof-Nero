import Q484.Curve.ExtendedEnd

namespace Q484.Curve
open Q484.Geometry CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
local notation "Ω" => AlgebraicClosure ℚ
local notation "GeoPoints" => WeierstrassCurve.Affine.Point (descentCurve Ω)

variable [DecidableEq (AlgebraicClosure ℚ)] (E : AbelianVariety ℚ)
  (t : E.pointsOver Ω ≃+ GeoPoints)
local notation "E₀" => ambientBase E.variety Ω
local notation "coordE" => (AddEquiv.trans (AddEquiv.symm (extendedPoints E)) t)

def geometricEllipticAction (g : E₀ ⟶ E₀) (hg : IsMonHom g) :
    AddMonoid.End GeoPoints :=
  let a : AddMonoid.End (schemePoints E₀ (fieldSource Ω)) :=
    { toFun := fun x => Additive.ofMul (x.toMul ≫ g)
      map_zero' := congrArg Additive.ofMul (MonObj.one_comp (X := fieldSource Ω) g)
      map_add' := fun x y => congrArg Additive.ofMul (MonObj.mul_comp x.toMul y.toMul g) }
  (coordE).toAddMonoidHom.comp (a.comp (coordE).symm.toAddMonoidHom)

theorem geometricEllipticAction_apply (g : E₀ ⟶ E₀) (hg : IsMonHom g)
    (x : schemePoints E₀ (fieldSource Ω)) :
    geometricEllipticAction E t g hg (coordE x) =
      coordE (Additive.ofMul (x.toMul ≫ g)) := by
  change coordE (Additive.ofMul (((coordE).symm (coordE x)).toMul ≫ g)) = _
  rw [AddEquiv.symm_apply_apply]

set_option maxHeartbeats 1200000 in
/-- Image of geometric group scheme endomorphisms in the given elliptic coordinates. -/
def geometricEllipticEnd : Subring (AddMonoid.End GeoPoints) where
  carrier := {u | ∃ g : E₀ ⟶ E₀, IsMonHom g ∧ ∀ x : schemePoints E₀ (fieldSource Ω),
    u (coordE x) = coordE (Additive.ofMul (x.toMul ≫ g))}
  zero_mem' := by
    refine ⟨1, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.one_def]
      infer_instance
    · rw [MonObj.comp_one]
      exact (map_zero coordE).symm
  one_mem' := by
    refine ⟨𝟙 _, inferInstance, fun x => ?_⟩
    rw [Category.comp_id]
    rfl
  add_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨f * g, ?_, fun x => ?_⟩
    · rw [CategoryTheory.Hom.mul_def]
      infer_instance
    · change u (coordE x) + v (coordE x) = _
      rw [hu, hv, MonObj.comp_mul]
      exact (map_add coordE (Additive.ofMul (x.toMul ≫ f)) (Additive.ofMul (x.toMul ≫ g))).symm
  neg_mem' := by
    rintro u ⟨f, hf, hu⟩
    refine ⟨f⁻¹, inferInstance, fun x => ?_⟩
    change -(u (coordE x)) = _
    rw [hu, GrpObj.comp_inv]
    exact (map_neg coordE (Additive.ofMul (x.toMul ≫ f))).symm
  mul_mem' := by
    rintro u v ⟨f, hf, hu⟩ ⟨g, hg, hv⟩
    refine ⟨g ≫ f, inferInstance, fun x => ?_⟩
    change u (v (coordE x)) = _
    rw [hv, hu]
    exact congrArg (fun z => coordE (Additive.ofMul z)) (Category.assoc x.toMul g f)

theorem mem_geometricEllipticEnd (f : AddMonoid.End GeoPoints) :
    f ∈ geometricEllipticEnd E t ↔ ∃ g : E₀ ⟶ E₀, IsMonHom g ∧
      ∀ x : schemePoints E₀ (fieldSource Ω),
        f (coordE x) = coordE (Additive.ofMul (x.toMul ≫ g)) := Iff.rfl

theorem geometricEllipticAction_mem (g : E₀ ⟶ E₀) (hg : IsMonHom g) :
    geometricEllipticAction E t g hg ∈ geometricEllipticEnd E t :=
  ⟨g, hg, geometricEllipticAction_apply E t g hg⟩

theorem geometricEllipticEnd_exists (f : geometricEllipticEnd E t) :
    ∃ (g : E₀ ⟶ E₀) (hg : IsMonHom g), f.val = geometricEllipticAction E t g hg := by
  obtain ⟨g, hg, h⟩ := (mem_geometricEllipticEnd E t f.val).mp f.property
  refine ⟨g, hg, AddMonoidHom.ext fun x => ?_⟩
  obtain ⟨y, rfl⟩ := (coordE).surjective x
  exact (h y).trans (geometricEllipticAction_apply E t g hg y).symm

end
end Q484.Curve
