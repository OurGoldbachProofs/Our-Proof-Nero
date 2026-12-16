import Q473Plus.Cad.ZeroLocus

open MeasureTheory Set

namespace Q473Plus.Cad

/-- Transfer the analytic zero-set argument from a single chart to Haar
measure by averaging all its right translates. No Jacobian formula is
needed. The coordinate measure may be restricted to a compact box. -/
theorem chart_translate_positive {X G : Type*} [MeasurableSpace X]
    [Group G] [MeasurableSpace G] [MeasurableMul₂ G]
    (μ : Measure G) [SFinite μ] (ν : Measure X) [SFinite ν]
    (hν : ν univ ≠ 0)
    (hi : ∀ a : G, ∀ S : Set G, μ ((fun x => a * x) ⁻¹' S) = μ S)
    (φ : X → G) (hφ : Measurable φ) (Z : Set G)
    (hm : MeasurableSet Z) (hpos : μ Z ≠ 0) :
    ∃ g : G, ν {x | φ x * g ∈ Z} ≠ 0 := by
  by_contra! h
  let E := (fun z : G × X => φ z.2 * z.1) ⁻¹' Z
  have he : MeasurableSet E := hm.preimage ((hφ.comp measurable_snd).mul measurable_fst)
  have hn := slice_null μ ν E he ∅ (measure_empty) (fun g _ => h g)
  rw [Measure.prod_apply_symm he] at hn
  have heq : (fun x => μ ((fun g => (g, x)) ⁻¹' E)) = fun _ : X => μ Z := by
    funext x
    exact hi (φ x) Z
  rw [heq, lintegral_const] at hn
  exact (mul_ne_zero hpos hν) hn

end Q473Plus.Cad
