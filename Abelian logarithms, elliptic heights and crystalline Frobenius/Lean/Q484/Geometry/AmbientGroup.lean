import Q484.Geometry.LocalAffine
import Q484.Geometry.TotalEval
import Q484.Geometry.TensorContinuous
import Q484.Geometry.AmbientAdd
import Q484.Geometry.AmbientOperations

open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology
open scoped TensorProduct CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section

attribute [local instance] fieldPointTopology sectionAlgebra

variable {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [Algebra K L]
  (A : Over (Spec (.of K))) [GrpObj A]

set_option maxHeartbeats 900000 in
theorem fieldPoint_mul_continuous :
    Continuous (fun z : (Over.mk (fieldSpecMap K L) ⟶ A) ×
      (Over.mk (fieldSpecMap K L) ⟶ A) => z.1 * z.2) := by
  apply continuous_of_local_affine
  rintro ⟨x,y⟩
  obtain ⟨U,hU,hx,_⟩ := exists_isAffineOpen_mem_and_subset
    (show x.left (⊥ : PrimeSpectrum L) ∈ (⊤ : A.left.Opens) from trivial)
  obtain ⟨V,hV,hy,_⟩ := exists_isAffineOpen_mem_and_subset
    (show y.left (⊥ : PrimeSpectrum L) ∈ (⊤ : A.left.Opens) from trivial)
  let m := fun z : (Over.mk (fieldSpecMap K L) ⟶ A) × (Over.mk (fieldSpecMap K L) ⟶ A) =>
    totalEval U x hx z.1
  let n := fun z : (Over.mk (fieldSpecMap K L) ⟶ A) × (Over.mk (fieldSpecMap K L) ⟶ A) =>
    totalEval V y hy z.2
  refine ⟨.of (Γ(A.left, U) ⊗[K] Γ(A.left, V)), ambientAdd (A := A) U V hU hV,
    fun z => (Algebra.TensorProduct.lift (m z) (n z) (fun _ _ => Commute.all _ _)).toRingHom,
    ?_, ?_⟩
  · intro a
    exact continuousAt_tensor_lift (x,y) m n
      (fun r => by
        change ContinuousAt ((fun a => totalEval U x hx a r) ∘ Prod.fst) (x,y)
        exact ContinuousAt.comp (continuousAt_totalEval U x hx r) continuousAt_fst)
      (fun s => by
        change ContinuousAt ((fun a => totalEval V y hy a s) ∘ Prod.snd) (x,y)
        exact ContinuousAt.comp (continuousAt_totalEval V y hy s) continuousAt_snd) a
  · have h1 := (continuous_fst.tendsto (x,y)).eventually
      ((fieldPoint_domain_open (A := A) (L := L) U).mem_nhds hx)
    have h2 := (continuous_snd.tendsto (x,y)).eventually
      ((fieldPoint_domain_open (A := A) (L := L) V).mem_nhds hy)
    filter_upwards [h1,h2] with z hz hw
    dsimp only [m,n]
    simp only [totalEval_of_mem U x hx z.1 hz, totalEval_of_mem V y hy z.2 hw]
    exact ambientAdd_points U V hU hV z.1 z.2 hz hw

attribute [local instance] VectorExtension.ambientTopology

theorem VectorExtension.ambientTopologicalAddGroup {B : AbelianVariety K}
    (E : VectorExtension B) : IsTopologicalAddGroup (E.ambientPoints L) where
  continuous_add := fieldPoint_mul_continuous L E.total
  continuous_neg := E.continuous_negation

attribute [local instance] AbelianVariety.ambientTopology

theorem AbelianVariety.ambientTopologicalAddGroup (B : AbelianVariety K) :
    IsTopologicalAddGroup (B.pointsOver L) where
  continuous_add := fieldPoint_mul_continuous L B.variety
  continuous_neg := by
    have h : (fun y : B.pointsOver L => -y) =
        fun y => Additive.ofMul (y.toMul ≫ pointNegation B.variety) := by
      funext y
      exact congrArg Additive.ofMul (pointNegation_apply y).symm
    rw [h]
    exact fieldPoint_map_continuous L (pointNegation B.variety)

end
end Q484.Geometry


