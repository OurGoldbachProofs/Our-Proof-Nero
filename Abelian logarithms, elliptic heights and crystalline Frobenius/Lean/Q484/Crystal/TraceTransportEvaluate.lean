import Q484.Crystal.TraceTransportMatrix
import Q484.Crystal.TraceTransportExpandSum
import Q484.Crystal.TraceTransportSummable

namespace Q484.Crystal
open MvPowerSeries
set_option maxHeartbeats 3600000

noncomputable def traceTransportValue {σ K : Type*} [NormedField K] (t : σ → K)
    (f : MvPowerSeries σ K) : K := ∑' d, traceTransportTerm t f d

theorem trace_transport_evaluate {σ K : Type*} [Fintype σ] [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] (q : ℕ) (hq : 1 < q)
    (P R F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (pr : P * R = 1) (rp : R * P = 1)
    (eq : F * P = P.map (expand (σ := σ) (R := K) q (by omega)) * (F.map constantCoeff).map C)
    (integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1)
    (b : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (R i j)‖ ≤ max 1 ((q : ℝ) * d.degree))
    (t : σ → K) (r : ℝ) (hr : r < 1) (ht : ∀ i, ‖t i‖ ≤ r) :
    P.map (traceTransportValue t) * R.map (traceTransportValue t) = 1 ∧
    R.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
    F.map (traceTransportValue t) * P.map (traceTransportValue t) =
      P.map (traceTransportValue (fun i => t i ^ q)) * F.map constantCoeff := by
  have nq : q ≠ 0 := by omega
  have ps (i j : Fin 2) : Summable (traceTransportTerm t (P i j)) :=
    trace_transport_summable q _ (fun d => (b i j d).1) t r hr ht
  have rs (i j : Fin 2) : Summable (traceTransportTerm t (R i j)) :=
    trace_transport_summable q _ (fun d => (b i j d).2) t r hr ht
  have fs (i j : Fin 2) : Summable (traceTransportTerm t (F i j)) :=
    trace_transport_summable q _ (fun d => (integral i j d).trans (le_max_left _ _)) t r hr ht
  have ht' (i : σ) : ‖t i ^ q‖ ≤ r := by
    rw [norm_pow]
    exact (pow_le_of_le_one (norm_nonneg _) ((ht i).trans hr.le) nq).trans (ht i)
  have ex (i j : Fin 2) := trace_transport_expand_sum q nq t (P i j)
    (trace_transport_summable q _ (fun d => (b i j d).1) _ r hr ht')
  have exeq : (P.map (expand (σ := σ) (R := K) q nq)).map (traceTransportValue t) =
      P.map (traceTransportValue (fun i => t i ^ q)) := by
    apply Matrix.ext
    intro i j
    exact (ex i j).tsum_eq
  unfold traceTransportValue at exeq ⊢
  refine ⟨?_,?_,?_⟩
  · rw [← trace_transport_matrix_mul P R t ps rs,pr,trace_transport_matrix_one]
  · rw [← trace_transport_matrix_mul R P t rs ps,rp,trace_transport_matrix_one]
  · rw [← trace_transport_matrix_mul F P t fs ps,eq,
      trace_transport_matrix_mul (P.map (expand (σ := σ) (R := K) q nq))
        ((F.map constantCoeff).map (C : K →+* MvPowerSeries σ K)) t
        (fun i j => (ex i j).summable)
        (trace_transport_matrix_constant_summable _ t),
      exeq,trace_transport_matrix_constant]

end Q484.Crystal


