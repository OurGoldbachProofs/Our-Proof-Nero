import Q484.Local.SmoothDimension
import Q484.Local.ProductReduction
import Q484.Local.AffineProductDimension

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped ENat

namespace Q484.Local

theorem properProductDimension {K : Type} [Field K]
    (X Y : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
    (a b : ℕ) (hx : topologicalKrullDim X.left ≤ (a : WithBot ℕ∞))
    (hy : topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞)) :
    topologicalKrullDim (X ⨯ Y).left ≤ ((a+b : ℕ) : WithBot ℕ∞) :=
  binaryDimension affineProductDimensionNat X Y a b hx hy

theorem properPowerDimension {K : Type} [Field K]
    (X Y : Over (Spec (.of K))) [IsProper X.hom] [IsProper Y.hom]
    (a b k : ℕ) (hx : topologicalKrullDim X.left ≤ (a : WithBot ℕ∞))
    (hy : topologicalKrullDim Y.left ≤ (b : WithBot ℕ∞)) :
    topologicalKrullDim (X ⨯ incidencePower (Fin k) Y).left ≤
      ((a+k*b : ℕ) : WithBot ℕ∞) :=
  powerDimension properProductDimension X Y a b k hx hy

theorem fixedDivisorDimensions (K : Type) [Field K] : divisorDimensions K :=
  dimensions_of_affine smoothDimension affineProductDimension

theorem geometricCounts {K L : Type} [Field K] [CharZero K] [Field L] [CharZero L]
    [IsAlgClosed L] (count : closedTorsionSource K L) : geometricIntersectionInput K L :=
  geometricIntersection_of_closed count (fixedDivisorDimensions K)

end Q484.Local
