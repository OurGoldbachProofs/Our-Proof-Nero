import Q484.Geometry.PullChart

open CategoryTheory AlgebraicGeometry TopologicalSpace

namespace Q484.Geometry
universe u

attribute [local instance] fieldPointTopology

/-- Preimages of subbasic opens are cut out by the pulled-back section. -/
theorem fieldPoint_map_continuous {K : Type u} [Field K]
    (L : Type u) [Field L] [Algebra K L] [TopologicalSpace L]
    {X Y : Over (Spec (.of K))} (f : X ⟶ Y) :
    Continuous (fun x : Over.mk (fieldSpecMap K L) ⟶ X => x ≫ f) := by
  unfold fieldPointTopology
  apply continuous_generateFrom_iff.mpr
  rintro W ⟨U, s, V, hV, rfl⟩
  exact fieldPoint_isOpen (A := X) (L := L) (f.left ⁻¹ᵁ U) (f.left.app U s) V hV

end Q484.Geometry
