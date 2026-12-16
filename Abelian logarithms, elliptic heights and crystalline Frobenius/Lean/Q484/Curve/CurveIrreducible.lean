import Q484.Geometry.AbelianTopology
import Q484.Geometry.OrbitDense

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
attribute [local instance] schemePointZariski pointZariski

variable {F : Type} [Field F] [IsAlgClosed F]
    (X : Over (Spec (.of F))) [LocallyOfFiniteType X.hom] [IrreducibleSpace X.left]
    (A : AbelianVariety F) (morph : X ⟶ A.variety)

theorem curve_points_irreducible :
    IsIrreducible (Set.univ : Set (fieldSource F ⟶ X)) := by
  have hs : Topology.IsInducing (pointSupport X) := ⟨rfl⟩
  have hr : IsIrreducible (Set.range (pointSupport X)) := by
    rw [← isIrreducible_iff_closure, (denseRange_pointSupport X).closure_range]
    exact IrreducibleSpace.isIrreducible_univ X.left
  obtain ⟨_,x,rfl⟩ := hr.nonempty
  refine ⟨⟨x,trivial⟩, ?_⟩
  intro U V hu hv
  obtain ⟨S,hS,rfl⟩ := hs.isOpen_iff.mp hu
  obtain ⟨T,hT,rfl⟩ := hs.isOpen_iff.mp hv
  rintro ⟨a,_,ha⟩ ⟨b,_,hb⟩
  obtain ⟨_,⟨z,rfl⟩,hz⟩ := hr.2 S T hS hT ⟨_,⟨a,rfl⟩,ha⟩ ⟨_,⟨b,rfl⟩,hb⟩
  exact ⟨z,trivial,hz⟩

theorem curve_image_irreducible :
    IsIrreducible (Set.range (fun x : fieldSource F ⟶ X =>
      (Additive.ofMul (x ≫ morph) : A.points))) := by
  rw [← Set.image_univ]
  apply (curve_points_irreducible X).image
  exact (pointZariski_continuous X A.variety morph).continuousOn

end Q484.Curve
