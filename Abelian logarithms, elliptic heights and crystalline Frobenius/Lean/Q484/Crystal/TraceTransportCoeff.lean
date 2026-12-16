import Mathlib.RingTheory.MvPowerSeries.Expand

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_coeff {σ R : Type*} [CommRing R] (q : ℕ) (hq : q ≠ 0)
    (f : MvPowerSeries σ R) (d : σ →₀ ℕ) :
    coeff d (expand q hq f) = 0 ∨
      ∃ a, q • a = d ∧ coeff d (expand q hq f) = coeff a f := by
  by_cases h : coeff d (expand q hq f) = 0
  · exact Or.inl h
  have hd : d ∈ (expand q hq f).support := h
  obtain ⟨a,_,ha⟩ := support_expand_subset q hq f hd
  change q • a = d at ha
  exact Or.inr ⟨a,ha,by rw [← ha,coeff_expand_smul]⟩

end Q484.Crystal
