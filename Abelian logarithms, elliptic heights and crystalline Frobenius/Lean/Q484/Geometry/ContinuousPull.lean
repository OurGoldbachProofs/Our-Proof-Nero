import Q484.Local.ChartFraction
import Q484.Geometry.PullChart

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Local

namespace Q484.Geometry

universe u

/-- A regular section evaluated on a continuous family of affine points
is continuous near any parameter whose point lies in its domain. -/
theorem continuousPull {R K : Type u} [CommRing R] [NontriviallyNormedField K]
    {E : Type*} [TopologicalSpace E]
    {X : Scheme.{u}} (f : Spec (.of R) ⟶ X) (U : X.Opens) (s : Γ(X, U))
    (ev : E → R →+* K) (c : E) (ha : ∀ a, ContinuousAt (fun z => ev z a) c)
    (h0 : (Spec.map (CommRingCat.ofHom (ev c)) ≫ f) (⊥ : PrimeSpectrum K) ∈ U)
    (g : E → K) (hg : ∀ᶠ z in 𝓝 c, ∀ hz,
      g z = sectionValue U s (Spec.map (CommRingCat.ofHom (ev z)) ≫ f) hz) :
    ContinuousAt g c ∧ ∀ᶠ z in 𝓝 c,
      (Spec.map (CommRingCat.ofHom (ev z)) ≫ f) (⊥ : PrimeSpectrum K) ∈ U := by
  obtain ⟨a, b, hb, h⟩ := chart_fraction_value (K := K) (f ⁻¹ᵁ U) (f.app U s)
    (PrimeSpectrum.comap (ev c) (⊥ : PrimeSpectrum K)) h0
  have hb0 : ev c b ≠ 0 := hb
  have hn : ∀ᶠ z in 𝓝 c, ev z b ≠ 0 := (ha b).eventually_ne hb0
  have heq : (fun z => ev z a / ev z b) =ᶠ[𝓝 c] g := by
    filter_upwards [hn, hg] with z hz hgz
    obtain ⟨hy, he⟩ := h (ev z) hz
    exact he.symm.trans (hgz hy).symm
  refine ⟨((ha a).div (ha b) hb0).congr heq, ?_⟩
  filter_upwards [hn] with z hz
  exact (h (ev z) hz).choose

end Q484.Geometry
