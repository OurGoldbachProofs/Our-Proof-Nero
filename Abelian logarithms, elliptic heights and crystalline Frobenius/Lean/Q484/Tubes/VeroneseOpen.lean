import Q484.Projection.Conclusion
import Q484.Projection.Veronese

open CategoryTheory AlgebraicGeometry Q484.Geometry MvPolynomial
namespace Q484.Tubes
open Q484.Projection Q484.Projection.ProjectiveChart

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
attribute [local instance] MvPolynomial.weightedGradedAlgebra

/-- The same discriminant used for the section estimates cuts out a
nonempty standard chart of a closed projective reembedding. -/
theorem veronese_open {F : Type} [Field F] {A : AbelianVariety F}
    {V : A.variety.left.Opens} [Algebra F Γ(A.variety.left, V)]
    {n : ℕ} (e : A.variety.left ⟶ space (Fin n) F) [IsClosedImmersion e]
    (he : e ≫ projection (Fin n) F = A.variety.hom) (i : Fin n)
    (q : poly F i →ₐ[F] Γ(A.variety.left, V))
    (h : Coordinates (A := A) (V := V) e i q) :
    ∃ (d r : ℕ) (t : Fin d → Γ(A.variety.left, V)) (w : Fin r → Γ(A.variety.left, V))
      (δ : Γ(A.variety.left, V)), δ ≠ 0 ∧
      IsAffineOpen (A.variety.left.basicOpen δ) ∧
      Dense (A.variety.left.basicOpen δ : Set A.variety.left) ∧
      Function.Surjective (aeval (R := F) (Sum.elim
        (fun j => algebraMap Γ(A.variety.left, V) (Localization.Away δ) (t j))
        (Sum.elim (fun j => algebraMap Γ(A.variety.left, V) (Localization.Away δ) (w j))
          (fun _ : Unit => IsLocalization.Away.invSelf δ)))) ∧
      SectionBounds F (fun j => q (X j)) t w δ ∧
      ∃ f : A.variety.left ⟶ space (Veronese.Coord (Fin n)) F, IsClosedImmersion f ∧
        f ≫ projection (Veronese.Coord (Fin n)) F = A.variety.hom ∧
        f ⁻¹ᵁ U F none = A.variety.left.basicOpen δ ∧ f ⁻¹ᵁ U F none ≠ ⊥ := by
  obtain ⟨d,r,t,w,δ,hδ,ha,hden,⟨k,g,hg,_,hopen⟩,hgen,hb⟩ := h
  obtain ⟨f,hc,hf,hu⟩ := Veronese.reembed_open A e he i g hg hopen
  refine ⟨d,r,t,w,δ,hδ,ha,hden,hgen,hb,f,hc,hf,hu,?_⟩
  rw [hu]
  letI : Nonempty A.variety.left := ⟨pointSupport A.variety A.origin⟩
  exact (TopologicalSpace.Opens.ne_bot_iff_nonempty _).mpr hden.nonempty

end Q484.Tubes
