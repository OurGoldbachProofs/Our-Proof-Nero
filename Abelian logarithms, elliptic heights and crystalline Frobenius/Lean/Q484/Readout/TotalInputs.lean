import Q484.Projection.TotalDifference

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Readout
open Q484.Geometry Q484.Projection MvPolynomial
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 1900000
set_option backward.isDefEq.respectTransparency false

theorem totalInputs {K L BIdx CIdx σ : Type} [Field K] [Field L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A)
    {U : A.variety.left.Opens} (hU : IsAffineOpen U) (δ : Γ(A.variety.left,U))
    (s : U.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = U.ι)
    (t : BIdx → Γ(A.variety.left,U)) (w : CIdx → Γ(A.variety.left,U))
    (a : Over.mk (fieldSpecMap K L) ⟶ E.total)
    (ha : a.left (⊥ : PrimeSpectrum L) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)
    (index : ((BIdx ⊕ CIdx ⊕ Unit) ⊕ Fin E.degree) → σ) (z : σ → L)
    (hz : ∀ j, z (index j) = ambientEval _ a ha
      (totalCoords E hU δ s hs (localizedFamily δ t w) j)) :
    let φ := ambientEval U (a ≫ E.projection) ((A.variety.left.basicOpen_le δ) ha)
    φ δ ≠ 0 ∧
    z ∘ (fun j => index (.inl j)) = Sum.elim (fun j => φ (t j))
      (Sum.elim (fun j => φ (w j)) (fun _ : Unit => (φ δ)⁻¹)) ∧
    ∀ j, z (index (.inr j)) = ambientEval _ a ha ((totalEquiv E hU δ s hs).symm (X j)) := by
  intro φ
  have hv := totalCoords_eval E hU δ s hs a ha t w
  have hi := congrArg (totalBase (totalEquiv E hU δ s hs) (ambientEval _ a ha))
    (IsLocalization.Away.mul_invSelf δ)
  rw [map_mul, map_one, totalBase_eval] at hi
  refine ⟨left_ne_zero_of_mul (ne_of_eq_of_ne hi one_ne_zero),?_,fun j => (hz _).trans (congrFun hv (.inr j))⟩
  funext j
  exact (hz _).trans (congrFun hv (.inl j))

end Q484.Readout



