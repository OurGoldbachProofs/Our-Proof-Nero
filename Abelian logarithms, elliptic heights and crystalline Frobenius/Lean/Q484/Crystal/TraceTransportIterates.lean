import Q484.Crystal.TraceTransportEvaluate
import Q484.Crystal.Transport

namespace Q484.Crystal
open MvPowerSeries
set_option maxHeartbeats 3000000

theorem trace_transport_at_iterates {σ K : Type*} [Fintype σ] [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (q : ℕ) (hq : 1 < q)
    (P R F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (pr : P * R = 1) (rp : R * P = 1)
    (eq : F * P = P.map (expand (σ := σ) (R := K) q (by omega)) * (F.map constantCoeff).map C)
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (b : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (R i j)‖ ≤ max 1 ((q : ℝ) * d.degree))
    (t : σ → K) (r : ℝ) (hr : r < 1) (ht : ∀ i, ‖t i‖ ≤ r) (n : ℕ) :
    let u := fun m : ℕ => fun i => t i ^ (q^m)
    frobeniusProduct (fun m => F.map (traceTransportValue (u m))) n =
      P.map (traceTransportValue (u n)) * (F.map constantCoeff)^n *
        R.map (traceTransportValue t) := by
  intro u
  have hu (m : ℕ) (i : σ) : ‖u m i‖ ≤ r := by
    unfold u
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) ((ht i).trans hr.le)
      (pow_ne_zero _ (by omega : q ≠ 0))).trans (ht i)
  have head : u 0 = t := by funext i; simp [u]
  have horizontal (m : ℕ) :
      F.map (traceTransportValue (u m)) * P.map (traceTransportValue (u m)) =
      P.map (traceTransportValue (u (m+1))) * F.map constantCoeff := by
    have step : u (m+1) = fun i => u m i ^ q := by
      funext i
      simp only [u,pow_succ q m,pow_mul]
    rw [step]
    exact (trace_transport_evaluate q hq P R F pr rp eq integral b (u m) r hr (hu m)).2.2
  have e := frobeniusProduct_transport (fun m => F.map (traceTransportValue (u m)))
    (fun m => P.map (traceTransportValue (u m))) (F.map constantCoeff) horizontal n
  rw [head] at e
  rw [← e,mul_assoc,(trace_transport_evaluate q hq P R F pr rp eq integral b t r hr ht).1,mul_one]

end Q484.Crystal
