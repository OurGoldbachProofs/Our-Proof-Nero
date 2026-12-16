import Q484.Tubes.Frame
import Q484.Tubes.Density
import Q484.Tubes.Atlas

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

/-- Construct a prepared box from an inverse Jacobian and a fibrewise
Weierstrass factorization in a metric frame. -/
theorem box_of_factorization {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [TopologicalSpace X] (μ : Measure Y) (f : Y → ℝ)
    (domain : Set Y) (coord : Y → X × ℂ) (meas : Measurable coord)
    (base : Measure X) [IsFiniteMeasure base]
    (target : Set (X × ℂ)) (hm : MeasurableSet target) (hc : IsCompact target)
    (hne : target.Nonempty) (maps : Set.MapsTo coord domain target)
    (J : X × ℂ → ℝ) (hj : ContinuousOn J target)
    (change : (μ.restrict domain).map coord =
      ((base.prod volume).restrict target).withDensity (fun z => ENNReal.ofReal (J z)))
    (frame : X × ℂ → ℝ) (unit : X × ℂ → ℂ)
    (hf : ContinuousOn frame target) (hu : ContinuousOn unit target)
    (hpos : ∀ x ∈ target, 0 < frame x) (hn : ∀ x ∈ target, unit x ≠ 0)
    (value : X × ℂ → ℝ) (hv : Measurable value)
    (pull : ∀ y ∈ domain, value (coord y) = f y)
    (u : ℕ) (hp : 0 < u)
    (factor : ∀ x : X, ∃ r : Fin u → ℂ, ∀ z : ℂ, (x,z) ∈ target →
      value (x,z) = frame (x,z) * ‖unit (x,z) * ∏ i, (z - r i)‖) :
    ∃ b : Box μ X f, b.domain = domain ∧ b.order = u := by
  obtain ⟨C,hC,hd⟩ := compact_density μ (base.prod volume) domain coord
    target hm hc hne J hj change
  obtain ⟨c,hc',hl⟩ := frame_bound hc hne frame unit hf hu hpos hn
  have hmass : base Set.univ ≤ ENNReal.ofReal (base Set.univ).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top base Set.univ)).ge
  refine ⟨⟨domain, coord, meas, base, _, ENNReal.toReal_nonneg, hmass, C, hC,
    hd, u, hp, c, hc', target, hm, maps, value, hv, pull, ?_⟩, rfl, rfl⟩
  intro x
  obtain ⟨r,hr⟩ := factor x
  refine ⟨r, ?_⟩
  intro z hz
  rw [hr z hz]
  exact hl (x,z) hz u z r

end Q484.Tubes
