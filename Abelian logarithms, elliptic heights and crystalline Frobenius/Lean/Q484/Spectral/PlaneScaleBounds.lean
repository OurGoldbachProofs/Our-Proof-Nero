import Q484.Spectral.StationEmbedding
import Q484.Spectral.StationTriangle

namespace Q484.Spectral

theorem planeScaleInterval {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsize : (s : ℝ) ≤ U) (Δ : Set (ℝ × ℝ) → ℝ)
    (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2) :
    1 ≤ Δ (Set.range (chainPosition s U)) ∧ Δ (Set.range (chainPosition s U)) ≤ 2 := by
  rw [chainPosition_range, stationTriangleScale hs (by linarith) hsize _ Δ hull triple,
    stationTriangleValue (η := (U ^ 20)⁻¹) rfl]
  have hi : ((U ^ 20)⁻¹)^2 ≤ 1 := by
    rw [inv_pow]
    exact inv_le_one_of_one_le₀ (one_le_pow₀ (one_le_pow₀ (by linarith : 1 ≤ U)))
  have lower := Real.sqrt_le_sqrt (show 1 ≤ 1 + 4 * ((U ^ 20)⁻¹)^2 by
    exact le_add_of_nonneg_right (by positivity))
  have upper := Real.sqrt_le_sqrt (show 1 + 4 * ((U ^ 20)⁻¹)^2 ≤ 9 by linarith)
  rw [Real.sqrt_one] at lower
  rw [show Real.sqrt 9 = 3 by norm_num] at upper
  constructor <;> linarith

theorem planeScaleBounds {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsize : (s : ℝ) ≤ U) (Δ : Set (ℝ × ℝ) → ℝ)
    (hull : ∀ A B, convexHull ℝ A = convexHull ℝ B → Δ A = Δ B)
    (triple : ∀ p q r, Δ {p,q,r} =
      (cartesianLength p q + cartesianLength r p + cartesianLength q r) / 2) :
    0 < Δ (Set.range (chainPosition s U)) ∧ Δ (Set.range (chainPosition s U)) ≤ 2 := by
  obtain ⟨hl, hr⟩ := planeScaleInterval hs hu hsize Δ hull triple
  exact ⟨zero_lt_one.trans_le hl, hr⟩

end Q484.Spectral
