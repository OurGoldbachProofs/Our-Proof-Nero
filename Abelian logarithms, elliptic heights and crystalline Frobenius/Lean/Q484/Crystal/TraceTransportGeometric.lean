import Q484.Crystal.TraceTransportSolution
import Q484.Crystal.TraceTransportSpecialization

namespace Q484.Crystal
open MvPowerSeries Filter Topology
set_option maxHeartbeats 5400000

theorem trace_transport_geometric {σ K : Type*} [NormedField K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ] [CompleteSpace K] (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (hM : ∀ i, (M i).trace = 0)
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) • (M i).map (expand (σ := σ) (R := K) q (by omega))) * F - F * M i) 
    (t : σ → K) (r : ℝ) (h0 : 0 ≤ r) (hr : r < 1) (ht : ∀ i, ‖t i‖ ≤ r)
    (E : ℕ → Matrix (Fin 2) (Fin 2) K) (N : ℕ)
    (step : ∀ n ≥ N, E (n+1) = F.map constantCoeff * E n)
    (s : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, ∀ i j, ‖(E n - frobeniusProduct
      (fun m => F.map (traceTransportValue (fun a => t a ^ (q^m)))) n) i j‖ ≤ s n)
    (hs : Tendsto (fun n : ℕ => (q : ℝ)^n * s n) atTop (𝓝 0)) :
    ∃ P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ R.map constantCoeff = 1 ∧ P * R = 1 ∧ R * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, R.map (pderiv i) = -(R * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (R i j)‖ ≤ max 1 ((q : ℝ) * d.degree)) ∧
      P.map (traceTransportValue t) * R.map (traceTransportValue t) = 1 ∧
      R.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ((q : K)⁻¹ • V)^N * E N = R.map (traceTransportValue t) := by
  obtain ⟨P,R,p0,r0,pr,rp,dp,dr,eq,b⟩ :=
    trace_transport_solution q hq M F V prod hv bound integral hM hF
  obtain ⟨l,k,_⟩ := trace_transport_evaluate q hq P R F pr rp eq integral b t r hr ht
  exact ⟨P,R,p0,r0,pr,rp,dp,dr,b,l,k,
    trace_transport_specialization q hq P R F pr rp p0 eq integral b V prod hv bound
      t r h0 hr ht E N step s he hs⟩

end Q484.Crystal
