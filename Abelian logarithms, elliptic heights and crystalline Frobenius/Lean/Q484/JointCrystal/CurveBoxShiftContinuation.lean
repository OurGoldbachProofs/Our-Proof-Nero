import Q484.JointCrystal.CurveBoxShiftFactorBound

namespace Q484.JointCrystal.CurveBoxShort
open Q484.HeightGrid PowerSeries
set_option maxHeartbeats 3000000

theorem shiftContinuation {K V : Type} [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] [AddCommGroup V] (D : CurveBoxShort K V)
    {x₁ y₁ x₂ y₂ x₃ y₃ b₁ b₂ b₃ m : K}
    (he₁ : y₁^2 = 4*x₁^3 - D.g₂*x₁ - D.g₃)
    (he₂ : y₂^2 = 4*x₂^3 - D.g₂*x₂ - D.g₃)
    (hne : x₁ ≠ x₂) (hm : y₂-y₁ = 2*m*(x₂-x₁))
    (hx : x₃ = m^2-x₁-x₂) (hy : y₃ = -y₁-2*m*(x₃-x₁))
    (hb : b₃ = b₁+b₂-m)
    {r : ℝ} {t : K} (hr : 0 < r) (hr₁ : r ≤ 1)
    (hfac : ∀ n : ℕ, r^n ≤ ‖(n.factorial : K)‖) (ht : (D.B/r/r)*‖t‖ < 1)
    (h₁ : ‖x₁‖ ≤ D.B ∧ ‖y₁‖ ≤ D.B ∧ ‖b₁‖ ≤ D.B)
    (h₃ : ‖x₃‖ ≤ D.B ∧ ‖y₃‖ ≤ D.B ∧ ‖b₃‖ ≤ D.B) :
    (∀ n, ‖coeff n (D.shiftH x₂ y₂ b₂)‖ ≤ max 1 ‖m‖ * (D.B/r/r)^n) ∧
    hValue (D.shiftH x₁ y₁ b₁) t * hValue (D.shiftH x₂ y₂ b₂) t =
      hValue (D.shiftFactor x₃ y₃ m) t * hValue (D.shiftH x₃ y₃ b₃) t := by
  obtain ⟨_,H₁⟩ := D.shiftValueData hr hr₁ hfac ht h₁
  obtain ⟨_,H₃⟩ := D.shiftValueData hr hr₁ hfac ht h₃
  have hB := zero_le_one.trans D.hB
  have B : 0 ≤ D.B/r/r := by positivity
  have le : D.B ≤ D.B/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right hB hr₁)
  have le' : D.B/r ≤ D.B/r/r := (le_div_iff₀ hr).mpr (mul_le_of_le_one_right (by positivity) hr₁)
  have R (n : ℕ) : ‖coeff n (D.shiftFactor x₃ y₃ m)‖ ≤ max 1 ‖m‖ * (D.B/r/r)^n :=
    (D.shiftFactorBound x₃ y₃ m h₃.1 h₃.2.1 n).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hB (le.trans le') n) (by positivity))
  have prod : D.shiftH x₁ y₁ b₁ * D.shiftH x₂ y₂ b₂ =
      D.shiftFactor x₃ y₃ m * D.shiftH x₃ y₃ b₃ :=
    D.shiftProduct he₁ he₂ hne hm hx hy hb
  have inv (n : ℕ) : ‖coeff n (D.shiftH x₁ y₁ b₁)⁻¹‖ ≤ 1*(D.B/r/r)^n := by
    rw [one_mul]
    have hzero : constantCoeff (D.shiftH x₁ y₁ b₁) = 1 := hSection_zero _ _ _
    exact hSeries_inv_bound hzero (fun k => by simpa using H₁ k) B n
  have H₂ (n : ℕ) : ‖coeff n (D.shiftH x₂ y₂ b₂)‖ ≤ max 1 ‖m‖ * (D.B/r/r)^n := by
    have h := hCoeff_mul inv (hCoeff_mul R H₃ B) B n
    have h0 : constantCoeff (D.shiftH x₁ y₁ b₁) = 1 := hSection_zero _ _ _
    rw [← prod,← mul_assoc,PowerSeries.inv_mul_cancel _ (by rw [h0]; exact one_ne_zero),
      one_mul,one_mul,mul_one] at h
    exact h
  refine ⟨H₂,?_⟩
  rw [← hValue_mul (hValue_summable H₁ B ht) (hValue_summable H₂ B ht),prod,
    hValue_mul (hValue_summable R B ht) (hValue_summable H₃ B ht)]

end Q484.JointCrystal.CurveBoxShort

