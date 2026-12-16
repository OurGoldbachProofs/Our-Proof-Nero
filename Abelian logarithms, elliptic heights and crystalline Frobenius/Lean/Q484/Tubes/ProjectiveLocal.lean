import Q484.Tubes.ProjectiveNorm
import Q484.Tubes.ProjectiveSum
import Q484.Tubes.ProjectivePull

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Tubes
open Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {Idx : Type} [Fintype Idx]

theorem project_chart (y : Spec (.of ℂ) ⟶ space Idx K) :
    ∃ j, inChart y j := by
  have h : y (⊥ : PrimeSpectrum ℂ) ∈ ⨆ j : Idx, U K j := by rw [cover]; trivial
  exact TopologicalSpace.Opens.mem_iSup.mp h

theorem projective_local (E : VectorExtension A) (e : A.variety.left ⟶ space Idx K)
    (i : Idx) (p₀ : fieldRows E.total ℂ) :
    ∃ (k M : ℕ) (V : (ambientBase E.total ℂ).left.Opens)
      (s : Γ((ambientBase E.total ℂ).left, V))
      (z : Fin k → Γ((ambientBase E.total ℂ).left, V)),
      pointSupport _ (ambientBasePoint p₀.toMul) ∈ V ∧
      ∀ (p : fieldRows E.total ℂ) (hp : pointSupport _ (ambientBasePoint p.toMul) ∈ V),
      projectiveNorm (projectPoint E e p) i =
        ((Real.sqrt (1 + ∑ a, ‖sectionValue V (z a) (ambientBasePoint p.toMul).left hp‖ ^ 2))⁻¹ : ℝ)^M *
          ‖sectionValue V s (ambientBasePoint p.toMul).left hp‖ := by
  obtain ⟨j,hj⟩ := project_chart (projectPoint E e p₀)
  obtain ⟨V,z,hm,hz⟩ := projective_pull E e j
  obtain ⟨k,r,hr⟩ := projectiveSum (K := K) j
  refine ⟨k,1,V,z i,fun a => z (r a),(hm _).mpr hj,?_⟩
  intro p hp
  have h := (hm p).mp hp
  rw [projectiveNorm_eq _ i j h, hr _ h, pow_one, div_eq_inv_mul]
  simp only [hz p hp h]

end Q484.Tubes


