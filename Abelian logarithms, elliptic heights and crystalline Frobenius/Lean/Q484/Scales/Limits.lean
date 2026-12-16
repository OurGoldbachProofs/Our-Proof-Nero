import Q484.Scales.Assembly
import Q484.Scales.LogLog
import Q484.Scales.Growth
import Q484.Scales.Lower

namespace Q484.Scales
open Filter Asymptotics Q484.Main

theorem scale_limits {b d : ℕ} {j : ℕ → ℕ} (hb : 0 < b)
    (hj : ∀ᶠ r in atTop, j r < d) :
    let m := fun r => stageSize d (level b d r) (j r)
    let D := fun r => degree b r (j r)
    ((fun r => Real.log (Real.log (m r : ℝ)) ^ 2) =o[atTop] (fun r => Real.log (D r : ℝ))) ∧
    ((fun r => Real.log (D r : ℝ)) =o[atTop] (fun r => Real.log (m r : ℝ))) ∧
    ((fun r => (window b r (j r) : ℝ)^2) =o[atTop] (fun r => Real.log (m r : ℝ))) ∧
    ((fun r => (count b r (j r) : ℝ)) =o[atTop] (fun r => Real.log (D r : ℝ))) := by
  intro m D
  have hK (i : ℕ) : 0 < 100^(d-i) := by positivity
  refine ⟨littleO_stages hj (fun r i => Real.log (Real.log
    (stageSize d (level b d r) i : ℝ)) ^ 2) (fun r i => Real.log (degree b r i : ℝ)) ?_,
    littleO_stages hj (fun r i => Real.log (degree b r i : ℝ))
      (fun r i => Real.log (stageSize d (level b d r) i : ℝ)) ?_,
    littleO_stages hj (fun r i => (window b r i : ℝ)^2)
      (fun r i => Real.log (stageSize d (level b d r) i : ℝ)) ?_,
    littleO_stages hj (fun r i => (count b r i : ℝ))
      (fun r i => Real.log (degree b r i : ℝ)) ?_⟩
  · exact fun i _ => (logLog_sq_isLittleO (cap b d) _ (hK i)).trans
      (r_isLittleO_log_degree hb i)
  · exact fun i hi => log_y_pow_t_littleO_log_m hb (hK i) (cap_gt hb hi.le)
  · exact fun i hi => sq_y_littleO_log_m (hK i) (cap_gt hb hi.le)
  · exact fun i _ => count_isLittleO_log_degree hb i

end Q484.Scales
