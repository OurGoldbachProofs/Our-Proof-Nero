import Q484.Geometry.BasePoints
import Q484.Local.PointTopology

open CategoryTheory AlgebraicGeometry TopologicalSpace CategoryTheory.Limits
open scoped CategoryTheory.MonObj
namespace Q484.Geometry

attribute [local instance] fieldPointTopology Q484.Local.pointAnalyticTopology

theorem ambientForgetPoint_continuous {K : Type} [Field K]
    (A : Over (Spec (.of K))) (L : Type) [NontriviallyNormedField L] [Algebra K L]
    [GrpObj (ambientBase A L)] [IsCommMonObj (ambientBase A L)] :
    Continuous (fun y : schemePoints (ambientBase A L) (fieldSource L) =>
      ambientForgetPoint y.toMul) := by
  let f := pullback.fst A.hom (fieldSpecMap K L)
  let j := fun y : schemePoints (ambientBase A L) (fieldSource L) =>
    fieldPointArrow L L ≫ y.toMul
  have hj : Continuous j := continuous_induced_dom
  have he (y : schemePoints (ambientBase A L) (fieldSource L)) :
      (j y).left = y.toMul.left := by
    change fieldSpecMap L L ≫ y.toMul.left = _
    have hi : fieldSpecMap L L = 𝟙 (Spec (.of L)) := by
      change Spec.map (𝟙 (CommRingCat.of L)) = _
      rw [Spec.map_id]
    rw [hi, Category.id_comp]
  apply continuous_generateFrom_iff.mpr
  rintro W ⟨U, s, V, hV, rfl⟩
  have h := (fieldPoint_isOpen (A := ambientBase A L) (L := L)
    (f ⁻¹ᵁ U) (f.app U s) V hV).preimage hj
  convert h using 1
  ext y
  simp only [Set.mem_preimage, Set.mem_ofPred_eq, he]
  rfl

end Q484.Geometry
