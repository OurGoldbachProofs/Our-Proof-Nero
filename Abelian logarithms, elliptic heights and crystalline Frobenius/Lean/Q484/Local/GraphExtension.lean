import Q484.Local.GraphClosure
import Q484.Local.FlowIdentity

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Topology ENNReal

namespace Q484.Local
universe u

/-- Extend an identity of scheme-valued curves by applying uniqueness to
the equations of the closed graph on an affine product chart. -/
theorem extendGraph {X Y S : Scheme.{u}} {R K : Type u} [CommRing R]
    [NontriviallyNormedField K] (f : X ⟶ Y) (g : Y ⟶ S) [IsSeparated g]
    (chart : Spec (CommRingCat.of R) ⟶ pullback (f ≫ g) g)
    (ev : K → R →+* K) {r : ℝ≥0∞}
    (hseries : ∀ a, ∃ P : FormalMultilinearSeries K K K, HasFPowerSeriesOnBall (fun z => ev z a) P (0 : K) r)
    (he : ∀ᶠ z in 𝓝 (0 : K),
      (Spec.map (CommRingCat.ofHom (ev z)) ≫ chart) ≫ pullback.fst (f ≫ g) g ≫ f =
      (Spec.map (CommRingCat.ofHom (ev z)) ≫ chart) ≫ pullback.snd (f ≫ g) g)
    (z : K) (hz : z ∈ Metric.eball (0 : K) r) :
    (Spec.map (CommRingCat.ofHom (ev z)) ≫ chart) ≫ pullback.fst (f ≫ g) g ≫ f =
      (Spec.map (CommRingCat.ofHom (ev z)) ≫ chart) ≫ pullback.snd (f ≫ g) g := by
  apply graph_field_eq
  intro a ha
  obtain ⟨P, hp⟩ := hseries a
  obtain ⟨Q, hq⟩ := hseries 0
  have hzero : HasFPowerSeriesOnBall (fun _ : K => (0 : K)) Q 0 r := by simpa using hq
  have hlocal : ∀ᶠ w in 𝓝 (0 : K), ev w a = 0 := by
    filter_upwards [he] with w hw
    let p := Spec.map (CommRingCat.ofHom (ev w)) ≫ chart
    let i := pullback.lift (𝟙 X) f (Category.id_comp (f ≫ g))
    have fac : (p ≫ pullback.fst (f ≫ g) g) ≫ i = p := by
      apply pullback.hom_ext
      · simp [i]
      · simpa [i, p] using hw
    apply (graph_chart_test f g chart (ev w)).mp _ a ha
    let o : PrimeSpectrum K := ⟨⊥, inferInstance⟩
    exact ⟨(p ≫ pullback.fst (f ≫ g) g) o,
      congrArg (fun q : Spec (.of K) ⟶ pullback (f ≫ g) g => q o) fac⟩
  exact (flow_identity hp hzero hlocal).2 hz

end Q484.Local

