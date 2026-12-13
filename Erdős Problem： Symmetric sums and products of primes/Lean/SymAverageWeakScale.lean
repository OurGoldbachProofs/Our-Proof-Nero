import Mathlib
open MeasureTheory Filter Topology
namespace Sym.Average
theorem unscale_weight {Ω : Type*} [MeasurableSpace Ω] {m : ℕ}
    (P : Measure Ω) (T : ℤ → Ω → Ω) (u v w : Ω → ℝ)
    (M : ℝ) (pos : 0 < M) (t : Fin m → AddCircle (1 : ℝ)) (χ : (Fin m → AddCircle (1 : ℝ)) → ℝ)
    (h : Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ x, (M⁻¹ * u (T (-(n:ℤ)) x)) * (M⁻¹ * v x) * (M⁻¹ * w (T n x)) ∂P) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ x, u (T (-(n:ℤ)) x) * v x * w (T n x) ∂P) atTop (𝓝 0) := by
  have h' := h.const_mul (M ^ 3)
  rw [mul_zero] at h'
  apply h'.congr'
  filter_upwards with N
  rw [mul_left_comm, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro n _
  rw [mul_left_comm, ← integral_const_mul]
  congr 1
  apply integral_congr_ae
  filter_upwards with x
  field_simp
#print axioms unscale_weight
end Sym.Average
