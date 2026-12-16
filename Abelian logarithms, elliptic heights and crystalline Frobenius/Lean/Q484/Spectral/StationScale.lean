import Q484.Spectral.HalfPerimeter

namespace Q484.Spectral
open Real

theorem stationScale {s i : ℕ} {x : ℕ → ℝ} {U : ℝ}
    (Δ : Set (ℝ × ℝ) → ℝ)
    (lower : ∀ p q r v, cartesianLength q r ≤ Δ {p,q,r,v})
    (tree : ∀ p q r v, Δ {p,q,r,v} ≤
      cartesianLength p q + cartesianLength q r + cartesianLength r v)
    (hu : 8 ≤ U) (hi : i < s)
    (h0 : 0 ≤ x i) (h1 : x (i+1) ≤ 1/2)
    (hs : (U^4)⁻¹ ≤ x (i+1) - x i) :
    let η := (U^20)⁻¹
    let a := Δ {(x i,0), stationPoint η (x i), stationPoint η (x (i+1)), (x (i+1),0)}
    0 < a ∧ a ≤ 2 * stationLength x η s i := by
  intro η a
  have hp : 0 < U := by linarith
  have he : 0 ≤ η := by unfold η; positivity
  have hm : x i ≤ x (i+1) := sub_nonneg.mp (le_trans (by positivity) hs)
  have hh : cartesianLength (stationPoint η (x i)) (stationPoint η (x (i+1))) =
      stationLength x η s i := by
    rw [stationLength, ite_eq_right hi.ne]
    unfold cartesianLength stationPoint
    simp only
    congr 1
    ring
  have hl : (U^4)⁻¹ ≤ stationLength x η s i := by
    refine le_trans ?_ (stationLengthBounds hi hm (by linarith) he).1
    simpa [stationProjection, hi.ne] using hs
  have hδ : 2 * η ≤ (U^4)⁻¹ := by
    unfold η
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity), inv_mul_eq_div,
      le_div_iff₀ (by positivity)]
    exact (mul_le_mul_of_nonneg_right (show 2 ≤ U by linarith) (by positivity : 0 ≤ U^4)).trans
      (by rw [← pow_succ']; exact pow_le_pow_right₀ (by linarith) (by decide))
  have hleft : cartesianLength (x i,0) (stationPoint η (x i)) ≤ η := by
    simp [cartesianLength, stationPoint, Real.sqrt_sq (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) h0)]
    <;> nlinarith only [mul_le_mul_of_nonneg_left (hm.trans h1) he]
  have hright : cartesianLength (stationPoint η (x (i+1))) (x (i+1),0) ≤ η := by
    simp [cartesianLength, stationPoint, Real.sqrt_sq (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) (h0.trans hm))]
    <;> nlinarith only [mul_le_mul_of_nonneg_left h1 he]
  constructor
  · exact lt_of_lt_of_le (lt_of_lt_of_le (by positivity) hl)
      (hh.symm.le.trans (lower _ _ _ _))
  · refine (tree _ _ _ _).trans ?_
    rw [hh]
    linarith only [hleft, hright, hδ, hl]

end Q484.Spectral
