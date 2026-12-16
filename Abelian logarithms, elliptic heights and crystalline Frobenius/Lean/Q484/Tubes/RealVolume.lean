import Mathlib

namespace Q484.Tubes
open MeasureTheory
open scoped ENNReal

theorem prepared_real_fibre_volume {u : ℕ} (root : Fin u → ℂ)
    (s : Set ℝ) {c r η : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hη : η < c * r ^ u)
    (h : ∀ z ∈ s, c * (∏ i, ‖(z : ℂ) - root i‖) ≤ η) :
    volume s ≤ (u : ℝ≥0∞) * (ENNReal.ofReal r * 2) := by
  have sub : s ⊆ ⋃ i, Set.Ioo ((root i).re - r) ((root i).re + r) := by
    intro z hz
    by_contra hn
    have hd : ∀ i, r ≤ ‖(z : ℂ) - root i‖ := by
      intro i
      by_contra! hi
      have hp := (Complex.abs_re_le_norm ((z : ℂ) - root i)).trans_lt hi
      rw [Complex.sub_re, Complex.ofReal_re, abs_lt] at hp
      exact hn (Set.mem_iUnion.mpr ⟨i, by
        exact Set.mem_Ioo.mpr ⟨by linarith [hp.1], by linarith [hp.2]⟩⟩)
    have hp : r ^ u ≤ ∏ i, ‖(z : ℂ) - root i‖ := by
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ : Fin u => fun _ => hr) (fun i _ => hd i))
    exact (not_le_of_gt hη) ((mul_le_mul_of_nonneg_left hp hc.le).trans (h z hz))
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  have hlen (a : ℝ) : volume (Set.Ioo (a - r) (a + r)) = ENNReal.ofReal r * 2 := by
    rw [Real.volume_Ioo, show a + r - (a - r) = r * 2 by ring, ENNReal.ofReal_mul hr]
    norm_num
  simp [tsum_fintype, hlen]

theorem prepared_real_volume_power {X : Type*} [MeasurableSpace X]
    (μ : Measure X) {u : ℕ} (hu : 0 < u)
    (s : Set (X × ℝ)) (hs : MeasurableSet s) {c η : ℝ} (hc : 0 < c)
    (hη : 0 < η)
    (h : ∀ x : X, ∃ root : Fin u → ℂ, ∀ z : ℝ, (x,z) ∈ s →
      c * (∏ i, ‖(z : ℂ) - root i‖) ≤ η) :
    (μ.prod volume) s ≤ (u : ℝ≥0∞) *
      (ENNReal.ofReal ((2 * η / c) ^ (1 / (u : ℝ))) * 2) * μ Set.univ := by
  have hx : 0 < 2 * η / c := by positivity
  have hn : (u : ℝ) ≠ 0 := by positivity
  have he : η < c * ((2 * η / c) ^ (1 / (u : ℝ))) ^ u := by
    rw [← Real.rpow_mul_natCast hx.le, div_mul_cancel₀ _ hn, Real.rpow_one,
      mul_div_cancel₀ _ hc.ne']
    linarith
  rw [Measure.prod_apply hs, ← lintegral_const]
  apply lintegral_mono
  intro x
  obtain ⟨root, hroot⟩ := h x
  exact prepared_real_fibre_volume root (Prod.mk x ⁻¹' s) hc (Real.rpow_nonneg hx.le _) he hroot

end Q484.Tubes
