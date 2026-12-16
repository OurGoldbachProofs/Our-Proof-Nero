import Q484.Crystal.TraceTransportMul

namespace Q484.Crystal

variable {σ K : Type*} [NormedField K]

theorem trace_transport_constant_sum (a : K) (t : σ → K) :
    HasSum (traceTransportTerm t (MvPowerSeries.C a)) a := by
  classical
  refine (hasSum_ite_eq (0 : σ →₀ ℕ) a).congr_fun ?_
  intro d
  by_cases h : d = 0
  · subst d
    simp [traceTransportTerm]
  · simp [traceTransportTerm,h,Ne.symm h,MvPowerSeries.coeff_C_of_ne_zero h]

theorem trace_transport_matrix_constant_summable (R : Matrix (Fin 2) (Fin 2) K) (t : σ → K) :
    ∀ i j, Summable (traceTransportTerm t ((R.map MvPowerSeries.C) i j)) :=
  fun i j => (trace_transport_constant_sum (R i j) t).summable

theorem trace_transport_matrix_constant (R : Matrix (Fin 2) (Fin 2) K) (t : σ → K) :
    (R.map MvPowerSeries.C).map (fun f => ∑' d, traceTransportTerm t f d) = R := by
  ext i j
  exact (trace_transport_constant_sum (R i j) t).tsum_eq

theorem trace_transport_matrix_one (t : σ → K) :
    (1 : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K)).map
      (fun f => ∑' d, traceTransportTerm t f d) = 1 := by
  have h : (1 : Matrix (Fin 2) (Fin 2) K).map (MvPowerSeries.C : K →+* MvPowerSeries σ K) = 1 := by
    apply Matrix.ext
    intro i j
    by_cases hij : i = j <;> simp [Matrix.one_apply,hij]
  rw [← h]
  exact trace_transport_matrix_constant 1 t

theorem trace_transport_matrix_mul [IsUltrametricDist K]
    (R S : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K)) (t : σ → K)
    (hR : ∀ i j, Summable (traceTransportTerm t (R i j)))
    (hS : ∀ i j, Summable (traceTransportTerm t (S i j))) :
    (R*S).map (fun f => ∑' d, traceTransportTerm t f d) =
      R.map (fun f => ∑' d, traceTransportTerm t f d) *
      S.map (fun f => ∑' d, traceTransportTerm t f d) := by
  ext i j
  simp only [Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two]
  apply HasSum.tsum_eq
  refine ((trace_transport_mul t _ _ (hR i 0) (hS 0 j)).add
    (trace_transport_mul t _ _ (hR i 1) (hS 1 j))).congr_fun ?_
  intro d
  simp only [traceTransportTerm,map_add,add_mul]

end Q484.Crystal

