import Q484.Curve.StollDenseArc

namespace Q484.Curve
open Filter Topology

theorem stollDenseGerm {k K : Type} [Field k] [Countable k] [NontriviallyNormedField K]
    [CompleteSpace K] [Algebra k K] {f g : K → K}
    (hf : ∀ᶠ z in 𝓝 0, ContinuousAt f z)
    (hg : ∀ᶠ z in 𝓝 0, ContinuousAt g z)
    (h : ∀ᶠ z in 𝓝 0, Transcendental k z → f z = g z) :
    f =ᶠ[𝓝 0] g := by
  obtain ⟨U,hu,ho,h0⟩ := mem_nhds_iff.mp (hf.and (hg.and h))
  have cf : Continuous (fun z : U => f z.val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hu z.property).1.comp continuous_subtype_val.continuousAt
  have cg : Continuous (fun z : U => g z.val) :=
    continuous_iff_continuousAt.mpr fun z =>
      (hu z.property).2.1.comp continuous_subtype_val.continuousAt
  have sub : {z : U | Transcendental k z.val} ⊆ {z : U | f z.val = g z.val} :=
    fun z hz => (hu z.property).2.2 hz
  filter_upwards [ho.mem_nhds h0] with z hz
  exact closure_minimal sub (isClosed_eq cf cg) (stollDenseArcOpen k K U ho ⟨z,hz⟩)

end Q484.Curve
