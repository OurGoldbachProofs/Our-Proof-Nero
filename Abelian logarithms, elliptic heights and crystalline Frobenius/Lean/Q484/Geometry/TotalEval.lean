import Q484.Geometry.AffineEval
import Q484.Geometry.Chart

open CategoryTheory AlgebraicGeometry Filter Topology

namespace Q484.Geometry
noncomputable section
open scoped Classical

variable {K L : Type} [Field K] [Field L] [Algebra K L]
  {A : Over (Spec (.of K))} (U : A.left.Opens)
  (x : Over.mk (fieldSpecMap K L) ⟶ A) (hx : x.left (⊥ : PrimeSpectrum L) ∈ U)

attribute [local instance] sectionAlgebra fieldPointTopology

/-- Extend evaluation outside the domain by the value at the chosen centre. -/
def totalEval (y : Over.mk (fieldSpecMap K L) ⟶ A) : Γ(A.left, U) →ₐ[K] L :=
  if hy : y.left (⊥ : PrimeSpectrum L) ∈ U then ambientEval U y hy else ambientEval U x hx

theorem totalEval_of_mem (y : Over.mk (fieldSpecMap K L) ⟶ A)
    (hy : y.left (⊥ : PrimeSpectrum L) ∈ U) :
    totalEval U x hx y = ambientEval U y hy :=
  dif_pos hy

theorem continuousAt_totalEval [TopologicalSpace L] (a : Γ(A.left, U)) :
    ContinuousAt (fun y => totalEval U x hx y a) x := by
  apply tendsto_def.mpr
  intro V hV
  obtain ⟨W, hWV, hW, hxW⟩ := mem_nhds_iff.mp hV
  have hval : sectionValue U a x.left hx ∈ W := by
    change totalEval U x hx x a ∈ W at hxW
    rw [totalEval_of_mem U x hx x hx] at hxW
    exact hxW
  refine mem_of_superset ((fieldPoint_isOpen (A := A) (L := L) U a W hW).mem_nhds
    (show ∃ h, sectionValue U a x.left h ∈ W from ⟨hx, hval⟩)) ?_
  rintro y ⟨hy, hvaly⟩
  change totalEval U x hx y a ∈ V
  rw [totalEval_of_mem U x hx y hy]
  exact hWV hvaly

end
end Q484.Geometry
