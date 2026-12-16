import Q484.Geometry.AmbientKernel
import Q484.Geometry.LocalAffine
import Q484.Geometry.ProjectedPieces
import Q484.Geometry.AmbientOperations

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Geometry
noncomputable section

variable {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)

theorem continuous_aeval_family {n : ℕ} (P : MvPolynomial (Fin n) K) :
    Continuous (fun v : Fin n → L => MvPolynomial.aeval v P) := by
  induction P using MvPolynomial.induction_on with
  | C a =>
    simp only [MvPolynomial.aeval_C]
    exact continuous_const
  | add P Q h₁ h₂ =>
    simp only [map_add]
    exact h₁.add h₂
  | mul_X P i h =>
    simp only [map_mul, MvPolynomial.aeval_X]
    exact h.mul (continuous_apply i)

attribute [local instance] fieldPointTopology VectorExtension.ambientTopology
  AbelianVariety.ambientTopology

theorem VectorExtension.ambientKernel_continuous :
    Continuous (E.ambientKernel L) := by
  change Continuous (fun v => (E.ambientKernel L v).toMul)
  apply continuous_of_local_affine
  intro v
  exact ⟨.of (MvPolynomial (Fin E.degree) K),
    (E.kernel (kernelTest K E.degree) (kernelVars K E.degree)).toMul.left,
    fun w => (MvPolynomial.aeval (R := K) w).toRingHom,
    fun a => (continuous_aeval_family L a).continuousAt,
    Eventually.of_forall fun w => (E.ambientKernel_left L w).symm⟩

theorem VectorExtension.cover_of_compact_projection
    [IsTopologicalAddGroup (A.pointsOver L)] (p : ℕ) (hp : 0 < p) (hc : ‖(p : L)‖ < 1)
    (ho : IsOpenMap (E.project (Over.mk (fieldSpecMap K L))))
    (hb : ∀ y : A.points, ∃ B : AddSubgroup (A.pointsOver L),
      IsCompact (B : Set (A.pointsOver L)) ∧ A.extend L y ∈ B)
    (H : AddSubgroup (E.ambientPoints L)) (hH : IsOpen (H : Set (E.ambientPoints L)))
    (x : E.points) : ∃ n : ℕ, 0 < n ∧
      n • restrictPoints E.total (fieldPointArrow K L) x ∈ H := by
  obtain ⟨B,hB,hx⟩ := hb (E.project (fieldSource K) x)
  refine projected_piece_positive_multiple p hp hc (E.ambientKernel L)
    (E.ambientKernel_continuous L) (E.project (Over.mk (fieldSpecMap K L)))
    (E.project_ker_le_ambientKernel L) ho H hH _ B hB ?_
  change Additive.ofMul ((fieldPointArrow K L ≫ x.toMul) ≫ E.projection) ∈ B
  rw [Category.assoc]
  exact hx

end
end Q484.Geometry
