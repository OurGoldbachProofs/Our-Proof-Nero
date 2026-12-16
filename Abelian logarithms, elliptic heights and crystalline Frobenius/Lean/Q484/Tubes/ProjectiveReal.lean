import Q484.Tubes.ProjectiveLocal
import Q484.Tubes.ProjectiveWitness
import Q484.Tubes.ComplexLabels
import Q484.Tubes.RealWitness

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Topology TensorProduct
namespace Q484.Tubes
open Q484.Geometry Q484.Readout Q484.Projection.ProjectiveChart Q484.Main Q484.Arch Q484.TangentBase

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {Idx : Type} [Fintype Idx]
    {E : VectorExtension A}

theorem projective_real
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp) (hs : Function.Surjective exp) {n d : ℕ}
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (basis : Module.Basis (Fin d) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (e : A.variety.left ⟶ space Idx K) (i : Idx) (hi : e ⁻¹ᵁ U K i ≠ ⊥) :
    ∃ x, projectiveNorm (projectPoint E e (label exp basis comparison x)) i ≠ 0 := by
  let P := fun y : Fin d → ℂ =>
    inChart (projectPoint E e (complexLabel exp basis comparison y)) i
  have hne : ∃ y, P y := by
    obtain ⟨p,hp⟩ := projective_witness E e i hi
    obtain ⟨y,hy⟩ := complexLabel_surjective exp basis comparison hs p
    exact ⟨y,by unfold P; rw [hy]; exact hp⟩
  have hloc : ∀ x, ∃ f : (Fin d → ℂ) → ℂ, AnalyticAt ℂ f x ∧
      ∀ᶠ y in 𝓝 x, f y ≠ 0 ↔ P y := by
    intro x
    obtain ⟨j,hj⟩ := project_chart (projectPoint E e (complexLabel exp basis comparison x))
    obtain ⟨V,z,hm,hz⟩ := projective_pull E e j
    obtain ⟨f,hf,he⟩ := complex_label hexp t basis comparison V (z i) x ((hm _).mpr hj)
    refine ⟨f,hf,?_⟩
    filter_upwards [he] with y hy
    obtain ⟨hp,hval⟩ := hy
    have h := (hm _).mp hp
    rw [hval, hz _ hp h i]
    exact affineCoord_ne _ j h i
  obtain ⟨x,hx⟩ := real_witness P hloc hne
  exact ⟨x, (projectiveNorm_ne _ i).mpr hx⟩

end Q484.Tubes


