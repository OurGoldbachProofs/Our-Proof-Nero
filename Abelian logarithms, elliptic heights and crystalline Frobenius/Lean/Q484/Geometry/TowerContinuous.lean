import Q484.Geometry.ModelTower
import Q484.Geometry.TowerChart
import Q484.Geometry.LocalAffine
import Q484.Geometry.TensorContinuous
import Q484.Geometry.TotalEval

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open scoped TensorProduct
namespace Q484.Spread.Model
open Q484.Geometry
noncomputable section

attribute [local instance] fieldPointTopology sectionAlgebra

variable {F K L : Type} [Field F] [Field K] [NontriviallyNormedField L]
    [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]
    {X : Over (Spec (.of F))} {Y : Over (Spec (.of K))} (M : Model X Y)

set_option maxHeartbeats 900000 in
theorem towerUp_continuous : Continuous (M.towerUp (L := L)) := by
  apply continuous_of_local_affine
  intro x
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x.left (⊥ : PrimeSpectrum L) ∈ (⊤ : X.left.Opens) from trivial)
  refine ⟨.of (Γ(X.left, U) ⊗[F] K), baseChart (A := X) (L := K) U hU ≫ M.iso.inv,
    fun z => (Algebra.TensorProduct.lift (totalEval U x hx z) (IsScalarTower.toAlgHom F K L)
      (fun _ _ => Commute.all _ _)).toRingHom, ?_, ?_⟩
  · intro a
    exact continuousAt_tensor_lift x (totalEval U x hx) (fun _ => IsScalarTower.toAlgHom F K L)
      (continuousAt_totalEval U x hx) (fun _ => continuousAt_const) a
  · filter_upwards [(fieldPoint_domain_open (A := X) (L := L) U).mem_nhds hx] with z hz
    simp only [totalEval_of_mem U x hx z hz]
    rw [← Category.assoc]
    exact congrArg (fun f => f ≫ M.iso.inv) (towerChart_points (K := K) U hU z hz)

end
end Q484.Spread.Model
