import Q484.HeightGrid.HValue

namespace Q484.HeightGrid
open PowerSeries
noncomputable section
variable {K : Type*} [NormedField K] [CompleteSpace K]

theorem hValue_one (q : K) : hValue 1 q = 1 := by
  unfold hValue
  rw [tsum_eq_single 0]
  · simp [coeff_zero_eq_constantCoeff]
  · intro n hn
    simp [coeff_one, hn]

theorem hValue_unit {P : PowerSeries K} {q : K} {B : ℝ}
    (hp : constantCoeff P = 1)
    (h : ∀ n, ‖P.coeff n‖ ≤ B^n ∧ ‖(P⁻¹).coeff n‖ ≤ B^n)
    (hB : 0 ≤ B) (hq : B * ‖q‖ < 1) :
    hValue P q ≠ 0 ∧ hValue P⁻¹ q = (hValue P q)⁻¹ := by
  have hs := hValue_summable (P := P) (A := 1)
    (fun n => by simpa using (h n).1) hB hq
  have ht := hValue_summable (P := P⁻¹) (A := 1)
    (fun n => by simpa using (h n).2) hB hq
  have he := hValue_mul hs ht
  rw [PowerSeries.mul_inv_cancel P (by rw [hp]; exact one_ne_zero), hValue_one] at he
  have hn : hValue P q ≠ 0 := left_ne_zero_of_mul (show hValue P q * hValue P⁻¹ q ≠ 0 by rw [← he]; exact one_ne_zero)
  refine ⟨hn, ?_⟩
  apply mul_left_cancel₀ hn
  rw [← he, mul_inv_cancel₀ hn]

end
end Q484.HeightGrid
