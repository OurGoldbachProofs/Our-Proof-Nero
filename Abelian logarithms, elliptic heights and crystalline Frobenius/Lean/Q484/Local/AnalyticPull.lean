import Q484.Local.ChartFraction
import Q484.Geometry.PullChart

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry

namespace Q484.Local

universe u

theorem analyticPull {R K : Type u} [CommRing R] [NontriviallyNormedField K]
    {E : Type*} [NormedAddCommGroup E] [NormedSpace K E]
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X) (U : X.Opens) (s : Γ(X, U))
    (ev : E → R →+* K) (ha : ∀ a, AnalyticAt K (fun z => ev z a) 0)
    (h0 : (Spec.map (CommRingCat.ofHom (ev 0)) ≫ f) (⊥ : PrimeSpectrum K) ∈ U)
    (g : E → K) (hg : ∀ z hz,
      g z = sectionValue U s (Spec.map (CommRingCat.ofHom (ev z)) ≫ f) hz) :
    AnalyticAt K g 0 := by
  obtain ⟨a, b, hb, h⟩ := chart_fraction_value (K := K) (f ⁻¹ᵁ U) (f.app U s)
    (PrimeSpectrum.comap (ev 0) (⊥ : PrimeSpectrum K)) h0
  have hb0 : ev 0 b ≠ 0 := hb
  have hn : ∀ᶠ z in 𝓝 (0 : E), ev z b ≠ 0 :=
    (ha b).continuousAt.eventually_ne hb0
  have heq : (fun z => ev z a / ev z b) =ᶠ[𝓝 (0 : E)] g := by
    filter_upwards [hn] with z hz
    obtain ⟨hy, he⟩ := h (ev z) hz
    exact he.symm.trans (hg z hy).symm
  exact ((ha a).div (ha b) hb0).congr heq

end Q484.Local
