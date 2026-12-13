import LebChebSingEulerGlue
import LebChebSingEulerRem
import LebChebSingEulerRL
import LebChebSingEulerHarmonic
open Real MeasureTheory Filter Topology
open scoped Real
namespace Leb
set_option maxHeartbeats 1000000 in
theorem euler_integral_limit :
    Tendsto (fun n : ℕ => (∫ u in (0 : ℝ)..2 * π * n, (1 - Real.cos u) / u) - Real.log (2 * π * n)) atTop (𝓝 Real.eulerMascheroniConstant) := by
  refine euler_glue eulerRem euler_rem_cont (fun _ => rfl) euler_rem_int
    (euler_cos_limit eulerRem euler_rem_cont) ?_ euler_harmonic
  intro n
  have h := eulerKernel_continuous (2*n)
  unfold eulerKernel at h
  rw [Nat.cast_mul, Nat.cast_ofNat] at h
  exact h.intervalIntegrable_of_Icc Real.pi_pos.le
#print axioms euler_integral_limit
end Leb


