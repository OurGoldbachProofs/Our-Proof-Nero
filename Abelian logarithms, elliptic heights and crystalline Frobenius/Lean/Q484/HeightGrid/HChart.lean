import Q484.HeightGrid.HParameter
import Q484.Signed.SigmaAnalyticChart
namespace Q484.HeightGrid
open PowerSeries Q484.Signed
noncomputable section
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem hChart_shift (P : PowerSeries K) (m : ℕ) (h₀ : constantCoeff P = 1)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hp : ∀ n, ‖coeff n (X^m * P)‖ ≤ A * B^n) :
    ∃ R : ℝ, 0 < R ∧ ∀ n, ‖coeff n P‖ ≤ R^n := by
  let M := 1+A*B^m
  have hM : 1 ≤ M := le_add_of_nonneg_right (by positivity)
  refine ⟨M*B, mul_pos (lt_of_lt_of_le zero_lt_one hM) hB, ?_⟩
  intro n
  by_cases hn : n = 0
  · simp [hn,coeff_zero_eq_constantCoeff,h₀]
  have h := hp (n+m)
  rw [coeff_X_pow_mul, Nat.add_comm, pow_add, ← mul_assoc] at h
  rw [mul_pow]
  exact h.trans (mul_le_mul_of_nonneg_right
    ((le_add_of_nonneg_left zero_le_one).trans (le_self_pow₀ hM hn)) (by positivity))

theorem hChart_normalized [CharZero K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {E : WeierstrassCurve K} {v : PowerSeries K} (d : SigmaFormalChart E v) :
    ∃ (X₀ Y₀ : PowerSeries K) (B : ℝ), 1 ≤ B ∧ constantCoeff X₀ = 1 ∧
      constantCoeff Y₀ = 1 ∧ X₀ * d.w = X^2 * d.t ∧ Y₀ * d.w = X^3 ∧
      hParameter X₀ Y₀ = d.t ∧
      (∀ n, ‖X₀.coeff n‖ ≤ B^n) ∧ (∀ n, ‖Y₀.coeff n‖ ≤ B^n) := by
  have dw := sigma_chart_derivative_w E d.t d.w d.zero_t d.zero_w d.equation d.tangent
  obtain ⟨A,B,hA,hB,h⟩ := sigma_ode_radius p E.a₂ E.a₄ E.a₆ d.t d.w
    d.zero_t d.zero_w d.tangent dw
  have ht : coeff 1 d.t = 1 := by
    have hh := congrArg (coeff 0) d.tangent
    rw [coeff_derivative] at hh
    simpa [coeff_zero_eq_constantCoeff,d.zero_t,d.zero_w] using hh
  obtain ⟨V,hw,hV⟩ := sigma_chart_cubic E d.t d.w d.zero_t d.zero_w ht d.equation
  let U := (1 + X^2*v)*V
  have hU : constantCoeff U = 1 := by simp [U,hV]
  have he : d.t = X*U := by
    apply mul_left_cancel₀ (pow_ne_zero 2 (PowerSeries.X_ne_zero (R := K)))
    rw [← d.coordinate, hw]
    unfold U
    ring
  obtain ⟨R,hR,hRu⟩ := hChart_shift U 1 hU hA hB
    (fun n => by rw [pow_one, ← he]; exact (h n).1)
  obtain ⟨S,hS,hSv⟩ := hChart_shift V 3 hV hA hB
    (fun n => by rw [← hw]; exact (h n).2)
  let D := max 1 (max R S)
  have hd : 1 ≤ D := le_max_left _ _
  have hd' : 0 ≤ D := zero_le_one.trans hd
  have hU' (n : ℕ) : ‖coeff n U‖ ≤ D^n :=
    (hRu n).trans (pow_le_pow_left₀ hR.le ((le_max_left _ _).trans (le_max_right _ _)) n)
  have hV' (n : ℕ) : ‖coeff n V‖ ≤ D^n :=
    (hSv n).trans (pow_le_pow_left₀ hS.le ((le_max_right _ _).trans (le_max_right _ _)) n)
  have hi := hSeries_inv_bound hV hV' hd'
  have hv₀ : constantCoeff V ≠ 0 := hV.trans_ne one_ne_zero
  have hv₁ : constantCoeff V⁻¹ = 1 := by simp [PowerSeries.constantCoeff_inv,hV]
  have hi' := PowerSeries.inv_mul_cancel V hv₀
  refine ⟨U*V⁻¹,V⁻¹,D,hd,by rw [map_mul,hU,hv₁,one_mul],hv₁,?_,?_,?_,
    hSeries_mul_bound hU' hi hd',hi⟩
  · rw [hw,he]
    linear_combination U * X^3 * hi'
  · rw [hw]
    linear_combination X^3 * hi'
  · rw [hParameter, he]
    linear_combination X * U * (PowerSeries.mul_inv_cancel V⁻¹ (hv₁.trans_ne one_ne_zero))

end
end Q484.HeightGrid
