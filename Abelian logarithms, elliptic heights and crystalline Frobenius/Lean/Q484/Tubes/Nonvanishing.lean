import Q484.Tubes.Regular
import Q484.Tubes.Density
import Q484.Tubes.Atlas

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

theorem box_of_nonvanishing {Y X : Type*} [MeasurableSpace Y] [MeasurableSpace X]
    [TopologicalSpace X] (μ : Measure Y) (f : Y → ℝ)
    (domain : Set Y) (coord : Y → X × ℂ) (meas : Measurable coord)
    (base : Measure X) [IsFiniteMeasure base]
    (target : Set (X × ℂ)) (hm : MeasurableSet target) (hc : IsCompact target)
    (hne : target.Nonempty) (maps : Set.MapsTo coord domain target)
    (J : X × ℂ → ℝ) (hj : ContinuousOn J target)
    (change : (μ.restrict domain).map coord =
      ((base.prod volume).restrict target).withDensity (fun z => ENNReal.ofReal (J z)))
    (value : X × ℂ → ℝ) (hv : Measurable value)
    (pull : ∀ y ∈ domain, value (coord y) = f y)
    (cont : ContinuousOn value target) (hp : ∀ y ∈ target, 0 < value y) :
    ∃ b : Box μ X f, b.domain = domain ∧ b.order = 1 := by
  obtain ⟨C,hC,hd⟩ := compact_density μ (base.prod volume) domain coord
    target hm hc hne J hj change
  obtain ⟨c,hc',hl⟩ := regular_chart hc hne value cont hp
  have hmass : base Set.univ ≤ ENNReal.ofReal (base Set.univ).toReal :=
    (ENNReal.ofReal_toReal (measure_ne_top base Set.univ)).ge
  exact ⟨⟨domain, coord, meas, base, _, ENNReal.toReal_nonneg, hmass, C, hC,
    hd, 1, Nat.one_pos, c, hc', target, hm, maps, value, hv, pull, hl⟩, rfl, rfl⟩

end Q484.Tubes
