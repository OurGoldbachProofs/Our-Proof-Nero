import Mathlib

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.ProjectiveChart
noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

abbrev grading (ι K : Type) [Field K] := weightedHomogeneousSubmodule K (1 : ι → ℕ)

abbrev space (ι K : Type) [Field K] : Scheme := Proj (grading ι K)

def constants (ι K : Type) [Field K] : K →+* ↥(grading ι K 0) where
  toFun a := ⟨C a, isHomogeneous_C ι a⟩
  map_one' := Subtype.ext (map_one C)
  map_zero' := Subtype.ext (map_zero C)
  map_add' a b := Subtype.ext (map_add C a b)
  map_mul' a b := Subtype.ext (map_mul C a b)

def projection (ι K : Type) [Field K] : space ι K ⟶ Spec (.of K) :=
  Proj.toSpecZero (grading ι K) ≫ Spec.map (CommRingCat.ofHom (constants ι K))

variable {ι : Type} (K : Type) [Field K] (i : ι)

abbrev U : (space ι K).Opens := Proj.basicOpen (grading ι K) (X i)

theorem degree_X : X i ∈ grading ι K 1 := isHomogeneous_X K i

theorem affine_U : IsAffineOpen (U K i) :=
  Proj.isAffineOpen_basicOpen (grading ι K) (X i) (degree_X K i) (by decide)

theorem cover (ι K : Type) [Field K] : (⨆ i : ι, U K i) = ⊤ := by
  apply Proj.iSup_basicOpen_eq_top' (grading ι K) X (fun j => ⟨1, degree_X K j⟩)
  apply top_unique
  intro p h
  clear h
  induction p using MvPolynomial.induction_on with
  | C a => exact (Algebra.adjoin ↥(grading ι K 0) (Set.range X)).algebraMap_mem (constants ι K a)
  | add f g hf hg => exact add_mem hf hg
  | mul_X f j hf => exact mul_mem hf (Algebra.subset_adjoin (Set.mem_range_self j))

abbrev chartRing := HomogeneousLocalization.Away (grading ι K) (X i)

def sectionEquiv : chartRing K i ≃+* Γ(space ι K, U K i) :=
  (Proj.basicOpenIsoAway (grading ι K) (X i) (degree_X K i) (by decide)).commRingCatIsoToRingEquiv

end
end Q484.Projection.ProjectiveChart
