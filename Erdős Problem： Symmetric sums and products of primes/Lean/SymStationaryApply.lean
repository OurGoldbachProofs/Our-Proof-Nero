import SymStationarySample
open MeasureTheory Filter Topology
open scoped ENNReal Classical
namespace SymPrime
theorem empirical_apply {N : ℕ} (h : 0 < N) {s : Set Ω} (hs : MeasurableSet s) :
    (empirical N : Measure Ω).real s =
      ((Finset.Ico N (2*N)).filter (fun k => sample N k ∈ s)).card / (N:ℝ) := by
  rw [← integral_indicator_one hs, empirical_integral h]
  simp [Set.indicator, div_eq_mul_inv,mul_comm]
end SymPrime
