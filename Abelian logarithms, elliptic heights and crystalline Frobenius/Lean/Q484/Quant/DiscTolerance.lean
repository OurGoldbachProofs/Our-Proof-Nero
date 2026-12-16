import Q484.MovingCompare.CostProfile
import Q484.Spectral.Identity

namespace Q484.Quant
open Filter Real Q484.Scales Q484.Spectral Q484.MovingCompare

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

/-- Scalar inputs to the two-error step of smallDiscJetTrace. -/
structure DiscTolerance (b q bits width copies : ℕ) (ideal diam tol Dhalf : ℝ) : Prop where
  hq : 0 < q
  hD : 0 < Dhalf
  hq' : b * Dhalf ≤ q
  htol : tol < 1
  hsmall : (3 / log 2) * tol + Dhalf⁻¹ < 1
  size : 0 ≤ (copies : ℝ) * ideal + diam *
    (log (Fintype.card (ChainEntries bits width copies)) / log 2)
  small : ((3 / log 2) * tol + Dhalf⁻¹) * ((copies : ℝ) * ideal + diam *
    (log (Fintype.card (ChainEntries bits width copies)) / log 2)) ≤ 1

/-- The shape of the size estimate in MovingCompare.Plane. -/
theorem disc_tolerance_of_profile {U W P threshold ideal diam : ℝ}
    {b q bits width copies : ℕ} (cost : CostProfile U W q P threshold)
    (hb : (b : ℝ) ≤ W) (hd : 0 < width)
    (hs : let z := (copies : ℝ) * ideal +
      diam * (copies * (3 * (bits : ℝ) + 2 * (log width / log 2)))
      0 ≤ z ∧ z ≤ U^102) :
    DiscTolerance b q bits width copies ideal diam ((2 : ℝ)^(-(U^350))) (4 * U^102) := by
  refine ⟨cost.hq, cost.hA, cost.hbig b hb, cost.htol, cost.hsmall, ?_, ?_⟩
  · rw [log_chainEntries bits width copies hd]
    exact hs.1
  · rw [log_chainEntries bits width copies hd]
    exact cost.hfinal _ hs.2

/-- At most U^100 copies, with a per-copy value at most U and diameter
at most two, give at most 5 U^101 for the complete error multiplier. -/
theorem disc_size {U ideal diam : ℝ} {bits width copies : ℕ}
    (hu : 8 ≤ U) (hd : 0 < width) (ht : (copies : ℝ) ≤ U^100)
    (hentry : 3 * (bits : ℝ) + 2 * (log width / log 2) ≤ 2 * U)
    (hi : 0 ≤ ideal) (hi' : ideal ≤ U) (hdiam : 0 ≤ diam) (hd' : diam ≤ 2) :
    let z := (copies : ℝ) * ideal +
      diam * (copies * (3 * (bits : ℝ) + 2 * (log width / log 2)))
    0 ≤ z ∧ z ≤ U^102 := by
  intro z
  have hu0 : 0 < U := by linarith
  have hlog := Real.log_nonneg (show (1 : ℝ) ≤ width by exact_mod_cast (show 1 ≤ width from hd))
  have htwo := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  unfold z
  refine ⟨by positivity, ?_⟩
  calc
    _ ≤ U^100 * U + 2 * (U^100 * (2 * U)) := by gcongr
    _ = 5 * U^101 := by ring
    _ ≤ U * U^101 := mul_le_mul_of_nonneg_right (by linarith only [hu]) (by positivity)
    _ = U^102 := by rw [mul_comm, ← pow_succ]

/-- One and the same paper scale supplies the precision, trace modulus
and tolerance, uniformly for all rounding lengths b up to W. -/
theorem disc_tolerance {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) {a : ℝ} (ha : 0 < a) (C : ℝ) :
    ∀ᶠ i in atTop,
      let U := (auxU k (m i) : ℝ)
      let W := (m i : ℝ) * smoothR (m i)^C
      let q := upperQ a (m i) (D i)
      ∀ b bits width copies : ℕ, ∀ ideal diam : ℝ, (b : ℝ) ≤ W → 0 < width →
        (copies : ℝ) ≤ U^100 → 3 * (bits : ℝ) + 2 * (log width / log 2) ≤ 2 * U →
        0 ≤ ideal → ideal ≤ U → 0 ≤ diam → diam ≤ 2 →
        DiscTolerance b q bits width copies ideal diam ((2 : ℝ)^(-(U^350))) (4 * U^102) := by
  filter_upwards [moving_cost_profile h hk ha C] with i cost
  intro U W q b bits width copies ideal diam hb hd ht hentry hi hi' hdiam hd'
  exact disc_tolerance_of_profile cost hb hd
    (disc_size cost.hu hd ht hentry hi hi' hdiam hd')

end Q484.Quant
