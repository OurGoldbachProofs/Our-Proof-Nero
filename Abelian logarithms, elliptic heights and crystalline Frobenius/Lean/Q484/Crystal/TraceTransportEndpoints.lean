import Q484.Crystal.TraceTransportDetValue
import Q484.Crystal.TraceTransportDet
import Q484.Crystal.TraceTransportGeometric
import Q484.Crystal.TraceTransportSpecialization

namespace Q484.Crystal
open MvPowerSeries Filter Topology
set_option maxHeartbeats 5400000

theorem trace_transport_endpoints {σ K : Type*} [NormedField K] [CharZero K]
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
    : ∃ P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ R.map constantCoeff = 1 ∧ P * R = 1 ∧ R * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, R.map (pderiv i) = -(R * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (R i j)‖ ≤ max 1 ((q : ℝ) * d.degree)) ∧
      ∀ (t : σ → K) (r : ℝ), 0 ≤ r → r < 1 → (∀ i, ‖t i‖ ≤ r) →
      (P.map (traceTransportValue t)).det = 1 ∧
      P.map (traceTransportValue t) * R.map (traceTransportValue t) = 1 ∧
      R.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ∀ (E : ℕ → Matrix (Fin 2) (Fin 2) K) (N : ℕ),
      (∀ n ≥ N, E (n+1) = F.map constantCoeff * E n) →
      ∀ (p b : ℝ), 1 < p → 0 < b → ∀ π : K, ‖π‖ = 1/p →
      (∀ᶠ n in atTop, ∀ i j, ∃ a : K, ‖a‖ ≤ 1 ∧
        (E n - frobeniusProduct (fun m => F.map (traceTransportValue
          (fun x => t x ^ (q^m)))) n) i j = π^⌊b*(q : ℝ)^n⌋₊ * a) →
      ((q : K)⁻¹ • V)^N * E N = R.map (traceTransportValue t) := by
  obtain ⟨P,R,p0,r0,pr,rp,dp,dr,eq,bnd⟩ :=
    trace_transport_solution q hq M F V prod hv bound integral hM hF
  refine ⟨P,R,p0,r0,pr,rp,dp,dr,bnd,?_⟩
  intro t r h0 hr ht
  obtain ⟨l,k,_⟩ := trace_transport_evaluate q hq P R F pr rp eq integral bnd t r hr ht
  have detP := trace_transport_det_value P t
    (fun i j => trace_transport_summable q _ (fun d => (bnd i j d).1) t r hr ht)
    (trace_transport_det_mv M P dp p0 hM)
  refine ⟨detP,l,k,?_⟩
  intro E N step p b hp hb π hπ cong
  refine trace_transport_specialization q hq P R F pr rp p0 eq integral bnd V prod hv bound
    t r h0 hr ht E N step (fun n => 1 / p^⌊b*(q : ℝ)^n⌋₊) ?_
    (transport_floor_decay p q b 1 hp (by exact_mod_cast hq) hb zero_le_one)
  filter_upwards [cong] with n hn
  intro i j
  obtain ⟨a,ha,he⟩ := hn i j
  rw [he,norm_mul,norm_pow,hπ,div_pow,one_pow]
  exact mul_le_of_le_one_right (by positivity) ha

end Q484.Crystal
