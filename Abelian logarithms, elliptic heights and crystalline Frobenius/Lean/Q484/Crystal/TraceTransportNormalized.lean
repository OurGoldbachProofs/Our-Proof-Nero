import Q484.Crystal.TraceTransportEntryLimit
import Q484.Crystal.TraceTransportNormalizedEq

namespace Q484.Crystal
open Filter Topology
set_option maxHeartbeats 3000000

theorem trace_transport_normalized {K : Type*} [NormedField K] [IsUltrametricDist K]
    [CharZero K] (q : ℕ) (hq : 0 < q)
    (B V R : Matrix (Fin 2) (Fin 2) K)
    (prod : V * B = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K))
    (hB : ∀ i j, ‖B i j‖ ≤ 1) (hv : ∀ i j, ‖V i j‖ ≤ 1)
    (bound : ‖(q : K)⁻¹‖ ≤ (q : ℝ))
    (T P E : ℕ → Matrix (Fin 2) (Fin 2) K)
    (eq : ∀ n, T n = P n * B^n * R)
    (N : ℕ) (step : ∀ n ≥ N, E (n+1) = B * E n)
    (s t : ℕ → ℝ)
    (he : ∀ᶠ n in atTop, ∀ i j, ‖(E n - T n) i j‖ ≤ s n)
    (hp : ∀ᶠ n in atTop, ∀ i j, ‖(P n - 1) i j‖ ≤ t n)
    (hs : Tendsto (fun n : ℕ => (q : ℝ)^n * s n) atTop (𝓝 0))
    (ht : Tendsto (fun n : ℕ => (q : ℝ)^n * t n) atTop (𝓝 0)) :
    ((q : K)⁻¹ • V)^N * E N = R := by
  let D := (q : K)⁻¹ • V
  have inv : D * B = 1 := by
    unfold D
    rw [Matrix.smul_mul,prod,smul_smul,inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hq.ne'),one_smul]
  have powers := trace_transport_power q B V hB hv bound
  apply Matrix.ext
  intro i j
  have lim := trace_transport_entry_limit D B R (fun n => P n - 1) (fun n => E n - T n) q
    (fun n a b => (powers n a b).2) (fun n a b => (powers n a b).1) s t he hp hs ht i j
  have hc : Tendsto (fun _ : ℕ => (D^N * E N - R) i j) atTop (𝓝 0) := by
    apply lim.congr'
    filter_upwards [eventually_ge_atTop N] with n hn
    rw [← trace_transport_normalized_eq (E := E n) inv (eq n),
      trace_transport_normalized_stable inv E step hn]
  have h : (D^N * E N - R) i j = 0 := tendsto_nhds_unique tendsto_const_nhds hc
  exact sub_eq_zero.mp h

end Q484.Crystal

