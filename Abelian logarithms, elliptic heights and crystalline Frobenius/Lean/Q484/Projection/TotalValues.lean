import Q484.Projection.TotalChart
import Q484.Projection.TotalEval

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
noncomputable section
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K L μ ν : Type} [Field K] [Field L] [Algebra K L]
  {A : AbelianVariety K} (E : VectorExtension A)
  {V : A.variety.left.Opens} (hV : IsAffineOpen V) (δ : Γ(A.variety.left, V))
  (s : V.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = V.ι)
  (y : Over.mk (fieldSpecMap K L) ⟶ E.total)
  (hy : y.left (⊥ : PrimeSpectrum L) ∈ E.projection.left ⁻¹ᵁ A.variety.left.basicOpen δ)

theorem totalBase_eval (r : Γ(A.variety.left,V)) :
    totalBase (totalEquiv E hV δ s hs) (ambientEval _ y hy)
      (algebraMap Γ(A.variety.left,V) (Localization.Away δ) r) =
      ambientEval V (y ≫ E.projection) ((A.variety.left.basicOpen_le δ) hy) r := by
  change ambientEval _ y hy ((totalEquiv E hV δ s hs).symm (C
    (algebraMap Γ(A.variety.left,V) (Localization.Away δ) r))) = _
  rw [totalEquiv_symm_base, totalEval]

theorem totalBase_inverse :
    totalBase (totalEquiv E hV δ s hs) (ambientEval _ y hy)
      (IsLocalization.Away.invSelf δ) =
      (ambientEval V (y ≫ E.projection) ((A.variety.left.basicOpen_le δ) hy) δ)⁻¹ := by
  have h := congrArg (totalBase (totalEquiv E hV δ s hs) (ambientEval _ y hy))
    (IsLocalization.Away.mul_invSelf δ)
  rw [map_mul, map_one, totalBase_eval] at h
  exact (inv_eq_of_mul_eq_one_right h).symm

def localizedFamily (t : μ → Γ(A.variety.left,V)) (w : ν → Γ(A.variety.left,V)) :
    μ ⊕ ν ⊕ Unit → Localization.Away δ :=
  Sum.elim (fun j => algebraMap Γ(A.variety.left,V) (Localization.Away δ) (t j))
    (Sum.elim (fun j => algebraMap Γ(A.variety.left,V) (Localization.Away δ) (w j))
      (fun _ => IsLocalization.Away.invSelf δ))

theorem totalCoords_eval (t : μ → Γ(A.variety.left,V)) (w : ν → Γ(A.variety.left,V)) :
    let φ := ambientEval V (y ≫ E.projection) ((A.variety.left.basicOpen_le δ) hy)
    (fun j => ambientEval _ y hy (totalCoords E hV δ s hs (localizedFamily δ t w) j)) =
      Sum.elim (Sum.elim (fun j => φ (t j))
        (Sum.elim (fun j => φ (w j)) (fun _ : Unit => (φ δ)⁻¹)))
        (fun j => ambientEval _ y hy ((totalEquiv E hV δ s hs).symm (X j))) := by
  dsimp only [totalCoords]
  rw [totalVars_eval]
  funext j
  rcases j with (j | j | j) | j
  · exact totalBase_eval E hV δ s hs y hy (t j)
  · exact totalBase_eval E hV δ s hs y hy (w j)
  · exact totalBase_inverse E hV δ s hs y hy
  · rfl

end
end Q484.Projection
