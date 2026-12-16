import Q484.Crystal.TraceTransportMatrix

namespace Q484.Crystal

theorem trace_transport_det_value {σ K : Type*} [NormedField K] [IsUltrametricDist K]
    (P : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K)) (t : σ → K)
    (hP : ∀ i j, Summable (traceTransportTerm t (P i j))) (hd : P.det = 1) :
    (P.map (fun f => ∑' d, traceTransportTerm t f d)).det = 1 := by
  have hs : HasSum (traceTransportTerm t P.det)
      (P.map (fun f => ∑' d, traceTransportTerm t f d)).det := by
    simp only [Matrix.det_fin_two, Matrix.map_apply]
    refine ((trace_transport_mul t _ _ (hP 0 0) (hP 1 1)).sub
      (trace_transport_mul t _ _ (hP 0 1) (hP 1 0))).congr_fun ?_
    intro d
    simp only [traceTransportTerm, map_sub, sub_mul]
  rw [hd] at hs
  exact hs.unique (by simpa only [map_one] using trace_transport_constant_sum (1 : K) t)

end Q484.Crystal
