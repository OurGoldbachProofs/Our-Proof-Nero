import Q484.Signed.CMMarkFactorialReceive
import Q484.Signed.CMMarkFactorialAnalytic
import Q484.HeightGrid.HValue

namespace Q484.Signed
open PowerSeries Q484.HeightGrid

variable {F K : Type} [Field F] [NumberField F] [NormedField K] [CharZero K]
    [CompleteSpace K] [IsUltrametricDist K] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] K]
    {base c : ℕ} {P Q : PowerSeries F} {R : ℝ} {z : K}

theorem CMFactorial.abs_sum (σ : F →+* K) (hP : CMFactorial base c P)
    (hr : 0 ≤ R) (hR : R * (p : ℝ)^c ≤ ‖(base : K)‖) (hz : ‖z‖ ≤ R*(1/2)) :
    Summable (fun n : ℕ => ‖coeff n (PowerSeries.map σ P) * z^n‖) := by
  apply Summable.of_norm_bounded
    (summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
  intro n
  rw [Real.norm_of_nonneg (norm_nonneg _), coeff_map]
  exact cm_mark_factorial_layer σ P z hz (CMFactorial.receive p σ hP hr hR) n

theorem CMFactorial.value_mul (σ : F →+* K) (hP : CMFactorial base c P)
    (hQ : CMFactorial base c Q) (hr : 0 ≤ R) (hR : R * (p : ℝ)^c ≤ ‖(base : K)‖)
    (hz : ‖z‖ ≤ R*(1/2)) :
    hValue (PowerSeries.map σ (P*Q)) z =
      hValue (PowerSeries.map σ P) z * hValue (PowerSeries.map σ Q) z := by
  rw [map_mul]
  exact hValue_mul (CMFactorial.abs_sum p σ hP hr hR hz)
    (CMFactorial.abs_sum p σ hQ hr hR hz)

end Q484.Signed
