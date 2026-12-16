import Q484.Crystal.TraceTransportRamified

namespace Q484.Crystal
open Filter

variable (K : Type*) [NormedField K] [IsUltrametricDist K]

theorem trace_transport_ball_nonunit (p : ℕ) (hlt : ‖(p : K)‖ < 1) :
    ¬ IsUnit (p : traceTransportBall K) := by
  intro hu
  obtain ⟨z, hz⟩ := (hu.dvd : (p : traceTransportBall K) ∣ 1)
  have he : (1 : K) = (p : K) * (z : K) := congrArg Subtype.val hz
  have h := congrArg (fun x : K => ‖x‖) he
  rw [norm_one, norm_mul] at h
  exact hlt.not_ge (h.le.trans (mul_le_of_le_one_right (norm_nonneg _) z.property))

theorem trace_transport_ball_mem_iff (p : ℕ) (hp : 0 < ‖(p : K)‖)
    (n : ℕ) (x : traceTransportBall K) :
    x ∈ (Ideal.span {(p : traceTransportBall K)}) ^ n ↔ ‖(x : K)‖ ≤ ‖(p : K)‖ ^ n := by
  rw [Ideal.span_singleton_pow, Ideal.mem_span_singleton]
  constructor
  · rintro ⟨z, rfl⟩
    change ‖(p : K) ^ n * (z : K)‖ ≤ _
    rw [norm_mul, norm_pow]
    exact mul_le_of_le_one_right (pow_nonneg hp.le _) z.property
  · intro hx
    have hn := pow_pos hp n
    rw [← norm_pow] at hn
    have hm : (x : K) / (p : K) ^ n ∈ traceTransportBall K := by
      change ‖(x : K) / (p : K) ^ n‖ ≤ 1
      rw [norm_div, div_le_one hn, norm_pow]
      exact hx
    refine ⟨⟨_, hm⟩, ?_⟩
    apply Subtype.ext
    change (x : K) = (p : K) ^ n * ((x : K) / (p : K) ^ n)
    rw [mul_comm, div_mul_cancel₀ _ (norm_pos_iff.mp hn)]

theorem trace_transport_ball_complete [CompleteSpace K] (p : ℕ)
    (hp : 0 < ‖(p : K)‖) (hlt : ‖(p : K)‖ < 1) :
    IsAdicComplete (Ideal.span {(p : traceTransportBall K)}) (traceTransportBall K) where
  haus' x h := by
    apply Subtype.ext
    change (x : K) = 0
    by_contra hx
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one (norm_pos_iff.mpr hx) hlt
    apply hn.not_ge
    apply (trace_transport_ball_mem_iff K p hp n x).mp
    simpa [SModEq.sub_mem] using h n
  prec' f h := by
    have bound (m n : ℕ) (hmn : m ≤ n) :
        ‖(f m : K) - (f n : K)‖ ≤ ‖(p : K)‖ ^ m := by
      apply (trace_transport_ball_mem_iff K p hp m (f m - f n)).mp
      simpa [SModEq.sub_mem] using h hmn
    have hc : CauchySeq (fun n => (f n : K)) := by
      apply Metric.cauchySeq_iff'.mpr
      intro ε hε
      obtain ⟨m, hm⟩ := exists_pow_lt_of_lt_one hε hlt
      refine ⟨m, fun n hn => ?_⟩
      rw [dist_comm, dist_eq_norm]
      exact (bound m n hn).trans_lt hm
    obtain ⟨x, hx⟩ := cauchySeq_tendsto_of_complete hc
    have hx' : ‖x‖ ≤ 1 := le_of_tendsto' hx.norm (fun n => (f n).property)
    refine ⟨⟨x, hx'⟩, ?_⟩
    intro m
    suffices f m - (⟨x, hx'⟩ : traceTransportBall K) ∈
        (Ideal.span {(p : traceTransportBall K)}) ^ m by
      simpa [SModEq.sub_mem] using this
    apply (trace_transport_ball_mem_iff K p hp m _).mpr
    change ‖(f m : K) - x‖ ≤ ‖(p : K)‖ ^ m
    exact le_of_tendsto (tendsto_const_nhds.sub hx).norm
      ((eventually_ge_atTop m).mono (fun n hn => bound m n hn))

end Q484.Crystal
