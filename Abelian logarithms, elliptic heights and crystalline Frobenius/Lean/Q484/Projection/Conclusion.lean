import Q484.Projection.Presentation
import Q484.Projection.Divisor
import Q484.Projection.Uniform
import Q484.Projection.Total
import Q484.Projection.Retained
import Q484.Projection.TensorLetter

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Projection
open ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {F : Type} [Field F] {A : AbelianVariety F}

def Coordinates {V : A.variety.left.Opens} [Algebra F Γ(A.variety.left, V)]
    {n : ℕ} (e : A.variety.left ⟶ space (Fin n) F) (i : Fin n)
    (q : poly F i →ₐ[F] Γ(A.variety.left, V)) : Prop :=
  ∃ (d r : ℕ) (t : Fin d → Γ(A.variety.left, V)) (w : Fin r → Γ(A.variety.left, V))
    (δ : Γ(A.variety.left, V)), δ ≠ 0 ∧
    IsAffineOpen (A.variety.left.basicOpen δ) ∧
    Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
    (∃ (k : ℕ) (g : MvPolynomial (Fin n) F), g.IsHomogeneous k ∧
      q (specialize F i g) = δ ∧
      e ⁻¹ᵁ Proj.basicOpen (grading (Fin n) F) (X i * g) = A.variety.left.basicOpen δ) ∧
    Function.Surjective (aeval (R := F) (Sum.elim
      (fun j => algebraMap Γ(A.variety.left, V) (Localization.Away δ) (t j))
      (Sum.elim (fun j => algebraMap Γ(A.variety.left, V) (Localization.Away δ) (w j))
        (fun _ : Unit => IsLocalization.Away.invSelf δ)))) ∧
    SectionBounds F (fun j => q (X j)) t w δ

/-- The choice of coordinates and discriminant open is independent of
the embedding into the complex numbers, of the section and of all scales. -/
theorem fixed_coordinates [CharZero F] (E : VectorExtension A) (h : ProjectiveEmbedding A) :
    ∃ (n : ℕ) (e : A.variety.left ⟶ space (Fin n) F) (i : Fin n),
      IsClosedImmersion e ∧ e ≫ projection (Fin n) F = A.variety.hom ∧
      pointSupport A.variety A.origin ∈ e ⁻¹ᵁ U F i ∧
      ∃ (hV : IsAffineOpen (e ⁻¹ᵁ U F i)) (_ : Algebra F Γ(A.variety.left, e ⁻¹ᵁ U F i)),
        Algebra.FiniteType F Γ(A.variety.left, e ⁻¹ᵁ U F i) ∧
        IsDomain Γ(A.variety.left, e ⁻¹ᵁ U F i) ∧
        hV.isoSpec.inv ≫ (e ⁻¹ᵁ U F i).ι ≫ A.variety.hom =
          Spec.map (CommRingCat.ofHom (algebraMap F Γ(A.variety.left, e ⁻¹ᵁ U F i))) ∧
        (∃ s : (e ⁻¹ᵁ U F i).toScheme ⟶ E.total.left,
          s ≫ E.projection.left = (e ⁻¹ᵁ U F i).ι) ∧
        ∃ q : poly F i →ₐ[F] Γ(A.variety.left, e ⁻¹ᵁ U F i), Function.Surjective q ∧
          (∀ p, q p = e.app (U F i) (chartEquiv F i p)) ∧
          Coordinates (A := A) (V := e ⁻¹ᵁ U F i) e i q := by
  obtain ⟨n, e, i, hc, he, hi, hV, alg, hft, hd, hbase, hs, q, hq, heq⟩ :=
    affine_at_origin E h
  obtain ⟨d, r, t, w, δ, hδ, ha, hden, hg, hgen, hb⟩ := presentation (A := A) hV q hq
  obtain ⟨k, g, hgh, hgs⟩ := hg
  refine ⟨n, e, i, hc, he, hi, hV, alg, hft, hd, hbase, hs, q, hq, heq,
    d, r, t, w, δ, hδ, ha, hden, ⟨k, g, hgh, hgs, ?_⟩, hgen, hb⟩
  rw [basicOpen_specialize F i g hgh, Scheme.preimage_basicOpen, ← heq, hgs]

end Q484.Projection


