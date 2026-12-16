import Q484.AddChange.Pivot
import Q484.Local.DualNaturality

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.AddChange MvPolynomial
namespace Q484.Projection

variable {I T K : Type} [Field K]

structure ShiftUniversal (A : AbelianVariety K) (e : A.variety.left ⟶ space I K)
    (l : T → I) where
  J : Ideal (MvPolynomial (T × I) K)
  u : T → (Over.mk (chartBase K (MvPolynomial (T × I) K ⧸ J)) ⟶ A.variety)
  lift : ∀ (F : Type) [Field F] [Algebra K F] (t : T → A.pointsOver F)
      (ht : ∀ r, (t r).toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r)),
      let z := fun p : T × I => pivotRatios e (l p.1) (t p.1) (ht p.1) p.2
      ∃ φ : (MvPolynomial (T × I) K ⧸ J) →ₐ[K] F,
        (∀ p, φ (Ideal.Quotient.mk J p) = aeval z p) ∧
        ∀ r, chartPull φ ≫ u r = (t r).toMul
  recover : ∀ (F : Type) [Field F] [Algebra K F]
      (φ : (MvPolynomial (T × I) K ⧸ J) →ₐ[K] F) (r : T),
      let y : A.pointsOver F := Additive.ofMul (chartPull φ ≫ u r)
      ∃ hy : y.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K (l r),
        ∀ j, pivotRatios e (l r) y hy j = φ (Ideal.Quotient.mk J (X (r, j)))

end Q484.Projection
