import Q484.Projection.PolynomialGenerators
import Q484.Projection.TorsorLocalized

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits Q484.Geometry MvPolynomial
namespace Q484.Projection
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000

variable {F σ : Type} [Field F] {A : AbelianVariety F}

/-- On the discriminant open the same generators, augmented by the vector
coordinates of one fixed splitting, suffice for the entire torsor. -/
theorem total_coordinates (E : VectorExtension A) {V : A.variety.left.Opens}
    (hV : IsAffineOpen V) (δ : Γ(A.variety.left, V)) [Algebra F Γ(A.variety.left, V)]
    (s : V.toScheme ⟶ E.total.left) (hs : s ≫ E.projection.left = V.ι)
    (x : σ → Localization.Away δ) (h : Function.Surjective (aeval (R := F) x))
    (y : Γ(pullback (A.variety.left.basicOpen δ).ι E.projection.left, ⊤)) :
    ∃ p : MvPolynomial (σ ⊕ Fin E.degree) F,
      aeval (Sum.elim (fun j => (C (x j) : MvPolynomial (Fin E.degree) (Localization.Away δ)))
        (fun j => X j)) p = torsorLocalized E hV δ s hs y :=
  polynomialGenerators_surjective x h (Fin E.degree) (torsorLocalized E hV δ s hs y)

end Q484.Projection
