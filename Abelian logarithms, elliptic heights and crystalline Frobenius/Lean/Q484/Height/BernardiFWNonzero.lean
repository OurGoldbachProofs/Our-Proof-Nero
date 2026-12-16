import Q484.Height.BernardiTaylor

namespace Q484.Height
open PowerSeries

variable {K : Type*} [CommRing K] [Nontrivial K] {σ : PowerSeries K}

theorem bernardiTaylor_ne_zero (h : coeff 1 σ = 1) (u : K) :
    bernardiTaylor σ u ≠ 0 := by
  intro he
  have hc := bernardiTaylor_coeff σ u 1 0
  simp [he, h] at hc

theorem bernardi_rescale_ne_zero (h : coeff 1 σ = 1) {u : K} (hu : u ≠ 0) :
    rescale u σ ≠ 0 := by
  intro he
  apply hu
  calc
    u = coeff 1 (rescale u σ) := by rw [coeff_rescale, h]; simp
    _ = 0 := by rw [he, map_zero]

theorem bernardi_C_rescale_ne_zero (h : coeff 1 σ = 1) {u : K} (hu : u ≠ 0) :
    (C (rescale u σ) : PowerSeries (PowerSeries K)) ≠ 0 := by
  intro he
  apply bernardi_rescale_ne_zero h hu
  simpa using congrArg constantCoeff he

theorem bernardi_fw_factors_ne_zero (h : coeff 1 σ = 1) {u v : K}
    (hu : u ≠ 0) (hs : u + v ≠ 0) :
    bernardiTaylor σ 0 ≠ 0 ∧
    (C (rescale (u + v) σ) : PowerSeries (PowerSeries K)) ≠ 0 ∧
    bernardiTaylor σ (v - u) ≠ 0 ∧ bernardiTaylor σ v ≠ 0 ∧
    (C (rescale u σ) : PowerSeries (PowerSeries K)) ≠ 0 ∧
    bernardiTaylor σ (-u) ≠ 0 :=
  ⟨bernardiTaylor_ne_zero h _, bernardi_C_rescale_ne_zero h hs,
    bernardiTaylor_ne_zero h _, bernardiTaylor_ne_zero h _,
    bernardi_C_rescale_ne_zero h hu, bernardiTaylor_ne_zero h _⟩

end Q484.Height
