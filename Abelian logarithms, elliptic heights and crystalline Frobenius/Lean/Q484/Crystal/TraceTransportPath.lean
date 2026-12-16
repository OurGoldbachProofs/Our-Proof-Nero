import Q484.Crystal.TraceTransportGauge

namespace Q484.Crystal
variable {K : Type*} [Field K]
open Matrix

private theorem trace_path_cancel {A B : Matrix (Fin 2) (Fin 2) K}
    (h : A * B = 1) (C : Matrix (Fin 2) (Fin 2) K) : A * (B * C) = C := by
  rw [← mul_assoc,h,one_mul]

theorem trace_transport_path (c c₀ c₁ : K)
    (P₀ P₁ R₀ R₁ A T : Matrix (Fin 2) (Fin 2) K)
    (p₀ : P₀ * R₀ = 1) (p₁ : P₁ * R₁ = 1)
    (r₀ : R₀ * P₀ = 1) (r₁ : R₁ * P₁ = 1)
    (d₀ : P₀.det = 1) (d₁ : P₁.det = 1) :
    let L := (traceGauge c₁ * P₁ * traceGauge (-c)) * (traceGauge c * R₀ * traceGauge (-c₀))
    let B := (traceGauge c₀ * P₀ * traceGauge (-c)) * (traceGauge c * R₁ * traceGauge (-c₁))
    L = traceGauge c₁ * P₁ * R₀ * traceGauge (-c₀) ∧
    B = traceGauge c₀ * P₀ * R₁ * traceGauge (-c₁) ∧
    L * B = 1 ∧ B * L = 1 ∧ B = L⁻¹ ∧ B.det = 1 ∧
    (B * T = A * B → T = B⁻¹ * A * B) := by
  intro L B
  have l : L = traceGauge c₁ * P₁ * R₀ * traceGauge (-c₀) := by
    simp only [L,mul_assoc,trace_path_cancel (trace_gauge_neg_mul c)]
  have b : B = traceGauge c₀ * P₀ * R₁ * traceGauge (-c₁) := by
    simp only [B,mul_assoc,trace_path_cancel (trace_gauge_neg_mul c)]
  have lb : L * B = 1 := by
    rw [l,b]
    simp only [mul_assoc,trace_path_cancel (trace_gauge_neg_mul c₀),
      trace_path_cancel r₀,trace_path_cancel p₁,trace_gauge_mul_neg]
  have bl : B * L = 1 := by
    rw [b,l]
    simp only [mul_assoc,trace_path_cancel (trace_gauge_neg_mul c₁),
      trace_path_cancel r₁,trace_path_cancel p₀,trace_gauge_mul_neg]
  have dr := congrArg Matrix.det p₁
  rw [Matrix.det_mul,d₁,one_mul,Matrix.det_one] at dr
  refine ⟨l,b,lb,bl,(Matrix.inv_eq_right_inv lb).symm,?_,?_⟩
  · rw [b]
    simp only [Matrix.det_mul,trace_gauge_det,d₀,dr,one_mul]
  · intro h
    rw [Matrix.inv_eq_right_inv bl,mul_assoc,← h,← mul_assoc,lb,one_mul]

end Q484.Crystal
