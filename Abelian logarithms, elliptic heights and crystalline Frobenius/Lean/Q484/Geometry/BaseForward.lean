import Q484.Geometry.BaseChart
import Q484.Geometry.LocalAffine
import Q484.Geometry.TensorContinuous
import Q484.Geometry.TotalEval
import Q484.Local.PointTopology

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section

attribute [local instance] fieldPointTopology sectionAlgebra Q484.Local.pointAnalyticTopology

set_option maxHeartbeats 900000 in
theorem ambientBasePoint_continuous {K : Type} [Field K]
    (A : Over (Spec (.of K))) (L : Type) [NontriviallyNormedField L] [Algebra K L]
    [GrpObj (ambientBase A L)] [IsCommMonObj (ambientBase A L)] :
    Continuous (fun x : Over.mk (fieldSpecMap K L) ⟶ A =>
      (Additive.ofMul (ambientBasePoint x) : schemePoints (ambientBase A L) (fieldSource L))) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun x : Over.mk (fieldSpecMap K L) ⟶ A =>
    fieldPointArrow L L ≫ ambientBasePoint x)
  apply continuous_of_local_affine
  intro x
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x.left (⊥ : PrimeSpectrum L) ∈ (⊤ : A.left.Opens) from trivial)
  refine ⟨.of (Γ(A.left, U) ⊗[K] L), baseChart (A := A) (L := L) U hU,
    fun z => (Algebra.TensorProduct.lift (totalEval U x hx z) (AlgHom.id K L)
      (fun _ _ => Commute.all _ _)).toRingHom, ?_, ?_⟩
  · intro a
    exact continuousAt_tensor_lift x (totalEval U x hx) (fun _ => AlgHom.id K L)
      (continuousAt_totalEval U x hx) (fun _ => continuousAt_const) a
  · filter_upwards [(fieldPoint_domain_open (A := A) (L := L) U).mem_nhds hx] with z hz
    have hi : fieldSpecMap L L = 𝟙 (Spec (.of L)) := by
      change Spec.map (𝟙 (CommRingCat.of L)) = _
      rw [Spec.map_id]
    have he : (fieldPointArrow L L ≫ ambientBasePoint z).left = (ambientBasePoint z).left := by
      change fieldSpecMap L L ≫ (ambientBasePoint z).left = _
      rw [hi]
      exact Category.id_comp _
    rw [he]
    simp only [totalEval_of_mem U x hx z hz]
    exact baseChart_points U hU z hz

end
end Q484.Geometry
