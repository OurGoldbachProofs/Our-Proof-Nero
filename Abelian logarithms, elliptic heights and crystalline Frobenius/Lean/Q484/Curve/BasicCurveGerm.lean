import Q484.Curve.BasicOpenAnalytic
import Q484.Curve.BasicOpenFinite
import Q484.Curve.RestrictAnalytic
import Q484.Curve.GenericAffinePoint

namespace Q484.Curve
open Q484.Geometry Q484.Local AlgebraicGeometry CategoryTheory Filter Topology
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {F R L : Type} [Field F] [CommRing R] [IsDomain R] [Algebra F R]
  [Algebra.FiniteType F R] [NontriviallyNormedField L] [Algebra F L]

theorem basic_curve_germ (x : L → R →ₐ[F] L) (ha : ∀ a, AnalyticAt L (fun z => x z a) 0)
    (t : R) (ht : Transcendental F (x 0 t))
    (hlin : (fun z => x z t) =ᶠ[𝓝 0] fun z => x 0 t + z)
    (b : R) (hb : b ≠ 0) (hn : x 0 b ≠ 0) :
    let X := Over.mk (chartBase F R)
    let U : X.left.Opens := PrimeSpectrum.basicOpen b
    letI : Algebra F Γ(Spec (.of R), PrimeSpectrum.basicOpen b) := sectionAlgebra (A := X) U
    ∃ (v : L → R →ₐ[F] L) (_ : v =ᶠ[𝓝 0] x)
      (hv : ∀ z, (basicChartPoint (v z)).left (⊥ : PrimeSpectrum L) ∈ U),
      Transcendental F (sectionValue U (affineConst U t) (basicChartPoint (v 0)).left (hv 0)) ∧
      (∃ S : Finset Γ(X.left,U), Algebra.adjoin F (S : Set Γ(X.left,U)) = ⊤ ∧
        ∀ a ∈ S, AnalyticAt L (fun z => sectionValue U a (basicChartPoint (v z)).left (hv z)) 0) ∧
      (fun z => sectionValue U (affineConst U t) (basicChartPoint (v z)).left (hv z)) =ᶠ[𝓝 0]
        fun z => sectionValue U (affineConst U t) (basicChartPoint (v 0)).left (hv 0) + z := by
  obtain ⟨v,he,hv,ha'⟩ := restrict_analytic x ha b hn
  let U := PrimeSpectrum.basicOpen b
  letI : Algebra F Γ(Spec (.of R), PrimeSpectrum.basicOpen b) := sectionAlgebra (A := Over.mk (chartBase F R)) U
  obtain ⟨S,hS⟩ := (basicOpenFinite F b hb).out
  refine ⟨v,he,fun z => basicChartMem b (v z) (hv z),?_,
    ⟨S,hS,fun a _ => basicOpenAnalytic b v hv ha' a⟩,?_⟩
  · rw [basicChartConst b (v 0) (hv 0) t,he.self_of_nhds]
    exact ht
  · filter_upwards [he,hlin] with z hz hl
    rw [basicChartConst b (v z) (hv z) t,basicChartConst b (v 0) (hv 0) t,hz,he.self_of_nhds]
    exact hl

end Q484.Curve
