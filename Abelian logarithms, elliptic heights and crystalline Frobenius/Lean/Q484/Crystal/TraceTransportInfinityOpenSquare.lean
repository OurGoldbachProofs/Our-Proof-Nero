import Q484.Crystal.TraceTransportInfinitySquare
import Q484.Crystal.TraceTransportOpenPoints

namespace Q484.Crystal
open Polynomial
universe u
variable {R S T U : Type u} [CommRing R] [CommRing S] [CommRing T] [CommRing U]
  [Algebra R S] [Algebra R T] [Algebra R U] [Algebra U S] [IsScalarTower R U S]
  {L J : Type*} {N : ℕ} {I : Ideal U} {K : Ideal S}
  {h : DividedPowers I} {k : DividedPowers K} {pos : 0 < N}
  {hN : (N : U) = 0} {hN' : (N : S) = 0}

theorem trace_infinity_open_square (W : WeierstrassCurve.Affine R)
    [Algebra (pdInfinityRing W) T] [IsScalarTower R (pdInfinityRing W) T]
    {E : PrimitiveSystem R (pdInfinityRing W) U L} {F : PrimitiveSystem R T S J}
    (P : TraceChartSystem E I h pos hN) (Q : TraceChartSystem F K k pos hN')
    (l : L → J) (pd : h.IsDPMorphism k (algebraMap U S)) (a b : L → U)
    (x y : T) (X' Y D : J → S) (vals : ∀ j, Q.atlas.f j x = X' j ∧ Q.atlas.f j y = Y j)
    (inv : ∀ j, Y j * D j = 1) :
    let X₀ := AdjoinRoot.of (pdInfinityPolynomial W) X
    let Z₀ := AdjoinRoot.root (pdInfinityPolynomial W)
    let c := algebraMap U (AdjoinRoot (X^N : U[X]))
    (algebraMap (pdInfinityRing W) T X₀ = x * algebraMap (pdInfinityRing W) T Z₀) →
    (y * algebraMap (pdInfinityRing W) T Z₀ = 1) →
    (∀ i, X' (l i)*D (l i) = algebraMap U S (P.atlas.f i X₀) ∧
      D (l i) = algebraMap U S (P.atlas.f i Z₀)) →
    (∀ i, a i*pdInfinityFx W (P.atlas.f i X₀) (P.atlas.f i Z₀)+
      b i*pdInfinityFz W (P.atlas.f i X₀) (P.atlas.f i Z₀) = 1) →
    (∀ i, c (b i)*(P.atlas.path i X₀-c (P.atlas.f i X₀))-
      c (a i)*(P.atlas.path i Z₀-c (P.atlas.f i Z₀)) = AdjoinRoot.root _) →
    Nonempty (TraceChartSquare P Q l) := by
  intro X₀ Z₀ c ht hz right bez coord
  exact trace_infinity_square W P Q l pd a b bez coord
    (trace_transport_open_points P.atlas Q.atlas l X₀ Z₀ x y ht hz X' Y D vals inv right)

end Q484.Crystal
