import Q484.Tubes.GridMargin
import Q484.Tubes.ProjectiveFrame

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Tubes
open Q484.Geometry Q484.Arch Q484.TangentBase Q484.Readout Q484.Projection.ProjectiveChart
open MvPolynomial Q484.PositiveSection
attribute [local instance] sectionAlgebra MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000

variable {K : Type} [Field K] [Algebra K ℂ] {A : AbelianVariety K} {E : VectorExtension A}
    {Idx : Type} [Fintype Idx] {n m : ℕ}

theorem grid_frame
    {exp : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) →+ fieldRows E.total ℂ}
    (hexp : complexExponential E exp)
    (e : (Fin n → ℂ) ≃ₗ[ℂ] lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (t : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin) ≃ₗ[ℂ] (Fin n → ℂ))
    (mark : lieSpace (ambientBase E.total ℂ) (baseOrigin ℂ E.origin))
    (f : A.variety.left ⟶ space (Fin m) K) (i : Fin m)
    (q : poly K i →ₐ[K] Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (hq : ∀ r, q r = f.app (U K i) (chartEquiv K i r))
    (δ : Γ(A.variety.left, f ⁻¹ᵁ U K i))
    (g : A.variety.left ⟶ space Idx K) (j : Idx)
    (hg : g ⁻¹ᵁ U K j = A.variety.left.basicOpen δ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {N : ℕ} [NeZero N] (x : FullGrid (Fin n) N)
      (a : Option (Fin n)) (eps : ℝ), 0 < eps → eps ≤ 1 →
      let p := exp (t.symm (gridLog e t mark x a))
      8 * eps ≤ projectiveNorm (projectPoint E f p) i →
      8 * eps ≤ projectiveNorm (projectPoint E g p) j →
      ∀ w : Fin n → ℂ, ‖w‖ < eps / B →
      let y := p + exp (t.symm w)
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ,
        4 * eps ≤ ‖frame (fun l => q (X l))
          (ambientEval (f ⁻¹ᵁ U K i) (y.toMul ≫ E.projection)
            (A.variety.left.basicOpen_le δ hy))‖ := by
  obtain ⟨B,hB,hf⟩ := grid_margin hexp e t mark f i
  obtain ⟨C,hC,hg'⟩ := grid_margin hexp e t mark g j
  refine ⟨max B C,hB.trans (le_max_left _ _),?_⟩
  intro N _ x a eps he h1 p hp hp' w hw y
  have hf' := hf x a eps he h1 hp w (hw.trans_le
    (div_le_div_of_nonneg_left he.le (zero_lt_one.trans_le hB) (le_max_left _ _)))
  have hd := hg' x a eps he h1 hp' w (hw.trans_le
    (div_le_div_of_nonneg_left he.le (zero_lt_one.trans_le hC) (le_max_right _ _)))
  have hy := projective_open_of_margin E g j hg y he hd
  refine ⟨hy,?_⟩
  exact hf'.trans_eq (projectiveFrame_eq E f i q hq y (A.variety.left.basicOpen_le δ hy)).symm

end Q484.Tubes
