import Q484.Crystal.TraceTransportIterates
import Q484.Crystal.TraceTransportTail
import Q484.Crystal.TraceTransportNormalized
import Q484.Crystal.TraceTransportDecay

namespace Q484.Crystal
open MvPowerSeries Filter Topology
set_option maxHeartbeats 4400000

theorem trace_transport_specialization {σ K : Type*} [Fintype σ] [NormedField K]
    [CompleteSpace K] [CharZero K] [IsUltrametricDist K] (q : ℕ) (hq : 1 < q)
    (P R F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (pr : P * R = 1) (rp : R * P = 1) (p0 : P.map constantCoeff = 1)
    (eq : F * P = P.map (expand (σ := σ) (R := K) q (by omega)) * (F.map constantCoeff).map C)
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (b : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (R i j)‖ ≤ max 1 ((q : ℝ) * d.degree))
    (V : Matrix (Fin 2) (Fin 2) K)
    (prod : V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hv : ∀ i j, ‖V i j‖ ≤ 1) (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (t : σ → K) (r : ℝ) (h0 : 0 ≤ r) (hr : r < 1) (ht : ∀ i, ‖t i‖ ≤ r)
    (E : ℕ → Matrix (Fin 2) (Fin 2) K) (N : ℕ)
    (step : ∀ n ≥ N, E (n+1) = F.map constantCoeff * E n)
    (s : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, ∀ i j, ‖(E n - frobeniusProduct
      (fun m => F.map (traceTransportValue (fun a => t a ^ (q^m)))) n) i j‖ ≤ s n)
    (hs : Tendsto (fun n : ℕ => (q : ℝ)^n * s n) atTop (𝓝 0)) :
    ((q : K)⁻¹ • V)^N * E N = R.map (traceTransportValue t) := by
  let u := fun m : ℕ => fun a => t a ^ (q^m)
  have hF : ∀ i j, ‖(F.map constantCoeff) i j‖ ≤ 1 := fun i j => integral i j 0
  obtain ⟨hl,small⟩ := trace_transport_decay q hq r h0 hr
  refine trace_transport_normalized q (by omega) (F.map constantCoeff) V
    (R.map (traceTransportValue t)) prod hF hv bound
    (frobeniusProduct (fun m => F.map (traceTransportValue (u m))))
    (fun m => P.map (traceTransportValue (u m))) E
    (trace_transport_at_iterates q hq P R F pr rp eq integral b t r hr ht)
    N step s (fun n => (q : ℝ)*r^(q^n)) he ?_ hs hl
  filter_upwards [small] with n hn
  intro i j
  rw [Matrix.sub_apply,← p0]
  exact trace_transport_tail_sub_constant q (by omega) (P i j) (fun d => (b i j d).1)
    (u n) _ (pow_nonneg h0 _) hn (fun a => by
      unfold u
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (ht a) _)

end Q484.Crystal
