import Mathlib

namespace Q484.Crystal
open IsUltrametricDist

section
variable {K : Type*} [CommRing K]

def traceGauge (c : K) : Matrix (Fin 2) (Fin 2) K := !![1,0;c,1]

theorem trace_gauge_det (c : K) : (traceGauge c).det = 1 := by
  simp [traceGauge,Matrix.det_fin_two]

theorem trace_gauge_mul_neg (c : K) : traceGauge c * traceGauge (-c) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [traceGauge,Matrix.mul_apply,Fin.sum_univ_two,Matrix.one_apply]

theorem trace_gauge_neg_mul (c : K) : traceGauge (-c) * traceGauge c = 1 := by
  simpa only [neg_neg] using trace_gauge_mul_neg (-c)

theorem trace_gauge_inv (c : K) : (traceGauge c)⁻¹ = traceGauge (-c) :=
  Matrix.inv_eq_right_inv (trace_gauge_mul_neg c)

end

variable {K : Type*} [NormedField K] [IsUltrametricDist K] [CharZero K]

theorem trace_transport_gauge (a₁ a₂ : K) (h₁ : ‖a₁‖ ≤ 1) (h₂ : ‖a₂‖ ≤ 1) :
    let c := -(a₁^2+4*a₂)/12
    (∀ i j, ‖traceGauge c i j‖ ≤ ‖(12 : K)⁻¹‖) ∧
    ∀ i j, ‖traceGauge (-c) i j‖ ≤ ‖(12 : K)⁻¹‖ := by
  intro c
  have four : ‖(4 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 4
  have twelve : ‖(12 : K)‖ ≤ 1 := by simpa using norm_natCast_le_one K 12
  have one : 1 ≤ ‖(12 : K)⁻¹‖ := by
    calc
      1 = ‖(12 : K) * (12 : K)⁻¹‖ := by rw [mul_inv_cancel₀ (by norm_num : (12 : K) ≠ 0),norm_one]
      _ ≤ _ := by rw [norm_mul]; exact mul_le_of_le_one_left (norm_nonneg _) twelve
  have hc : ‖c‖ ≤ ‖(12 : K)⁻¹‖ := by
    unfold c
    rw [div_eq_mul_inv,norm_mul,norm_neg]
    apply mul_le_of_le_one_left (norm_nonneg _)
    apply (norm_add_le_max _ _).trans
    apply max_le
    · rw [pow_two,norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) h₁).trans h₁
    · rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) four).trans h₂
  have h (u : K) (hu : ‖u‖ ≤ ‖(12 : K)⁻¹‖) :
      ∀ i j, ‖traceGauge u i j‖ ≤ ‖(12 : K)⁻¹‖ := by
    intro i j
    fin_cases i <;> fin_cases j
    · change ‖(1 : K)‖ ≤ _
      rwa [norm_one]
    · change ‖(0 : K)‖ ≤ _
      rw [norm_zero]
      exact norm_nonneg _
    · exact hu
    · change ‖(1 : K)‖ ≤ _
      rwa [norm_one]
  exact ⟨h c hc,h (-c) (by rwa [norm_neg])⟩

end Q484.Crystal


