import Q484.Crystal.TraceTransportIntegralOrbit
import Q484.Crystal.TraceTransportIntegralClose
import Q484.Crystal.TraceTransportEndpointFamily

namespace Q484.Crystal
open Filter MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [NormedField K] [CompleteSpace K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 8000000

theorem trace_transport_integral_compare
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r)
    (h : TraceFrobRelated p r A (A.map (expand (p^r) (by omega)).toRingHom))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (t : σ → K) (ht : ∀ i, ‖t i‖ < 1)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (b : ℝ) (hb : 0 < b) (htb : ∀ i, ‖t i‖ ≤ (p:ℝ)^(-b)) :
    let F := (h.matrix hu).map (MvPowerSeries.map f)
    let q := p^r
    ∃ (E : ℕ → Matrix (Fin 2) (Fin 2) K) (N : ℕ),
      (∀ n ≥ N, ∃ l : TraceFrobRelated p (r*n) (A.map (traceIntegralEval f hf t ht))
        (A.map (traceIntegralConstant f hf)), E n = (l.matrix hv).map (traceTransportBall K).subtype) ∧
      (∀ n ≥ N, E (n+1) = F.map constantCoeff * E n) ∧
      ∀ᶠ n in atTop, ∀ i j, ∃ a : K, ‖a‖ ≤ 1 ∧
        (E n - frobeniusProduct (fun m => F.map (traceTransportValue
          (fun x => t x^(q^m)))) n) i j = (p:K)^⌊b*(q:ℝ)^n⌋₊*a := by
  intro F q
  have nq : q ≠ 0 := by unfold q; omega
  let g := traceIntegralOrbit f hf t ht q nq
  let m := fun n : ℕ => ⌊b*(q:ℝ)^n⌋₊
  have pos : ∀ᶠ n in atTop, 0 < m n := by
    have hq' : 1 < (q:ℝ) := by exact_mod_cast hq
    filter_upwards [(tendsto_pow_atTop_atTop_of_one_lt hq').eventually
      (eventually_ge_atTop (1/b))] with n hn
    change 1 ≤ ⌊b*(q:ℝ)^n⌋₊
    apply Nat.le_floor
    simpa only [Nat.cast_one] using (div_le_iff₀' hb).mp hn
  obtain ⟨E,N,rel,step,close⟩ := trace_transport_endpoint_family A _ h hu hv g
    (traceIntegralConstant f hf) (trace_integral_orbit_step f hf t ht q nq)
    (trace_integral_constant_fixed f hf q nq) (traceTransportBall K).subtype
    (fun x => x.property) m pos (Eventually.of_forall fun n x =>
      trace_transport_integral_close f hf t p hp hπ b hb htb q hq n x)
  have eg : g 0 = traceIntegralEval f hf t ht := by
    apply RingHom.ext
    intro x
    apply Subtype.ext
    simp only [g,traceIntegralOrbit,trace_integral_eval_coe,pow_zero,pow_one]
  rw [eg] at rel
  rw [trace_integral_constant_matrix] at step
  simp only [map_natCast] at close
  exact ⟨E,N,rel,step,close⟩

end Q484.Crystal

