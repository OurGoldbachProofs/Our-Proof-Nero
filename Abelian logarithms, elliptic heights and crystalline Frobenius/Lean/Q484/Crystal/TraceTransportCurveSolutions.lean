import Q484.Crystal.TraceTransportIntegralCompare
import Q484.Crystal.TraceTransportEndpoints

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 9500000

theorem trace_transport_curve_solutions
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r)
    (h : TraceFrobRelated p r A (A.map (expand (p^r) (by omega)).toRingHom))
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ))
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (V : Matrix (Fin 2) (Fin 2) K) (hV : ∀ i j, ‖V i j‖ ≤ 1) :
    let F := (h.matrix hu).map (MvPowerSeries.map f)
    let q := p^r
    V * F.map constantCoeff = (q : K) • (1 : Matrix (Fin 2) (Fin 2) K) →
    (∀ i, (M i).trace = 0) →
    (∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) •
        (M i).map (expand (σ := σ) (R := K) q (by unfold q; omega))) * F - F * M i) →
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 ((q : ℝ) * d.degree)) ∧
      ∀ (t : σ → K) (ht : ∀ i, ‖t i‖ < 1) (b : ℝ), 0 < b →
      (∀ i, ‖t i‖ ≤ (p:ℝ)^(-b)) →
      (P.map (traceTransportValue t)).det = 1 ∧
      P.map (traceTransportValue t) * B.map (traceTransportValue t) = 1 ∧
      B.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ∃ N : ℕ, ∃ l : TraceFrobRelated p (r*N) (A.map (traceIntegralEval f hf t ht))
        (A.map (traceIntegralConstant f hf)),
        ((q:K)⁻¹ • V)^N * (l.matrix hv).map (traceTransportBall K).subtype =
          B.map (traceTransportValue t) := by
  intro F q prod hM hF
  have bound : ‖(q:K)⁻¹‖ ≤ (q:ℝ) := by
    dsimp only [q]
    rw [norm_inv,Nat.cast_pow,Nat.cast_pow,norm_pow,hπ,one_div,inv_pow,inv_inv]
  have integral : ∀ i j d, ‖coeff d (F i j)‖ ≤ 1 := by
    intro i j d
    unfold F
    rw [Matrix.map_apply,coeff_map]
    exact hf _
  obtain ⟨P,B,hp₀,hb₀,pr,rp,dp,dr,bnd,e⟩ :=
    trace_transport_endpoints q hq M F V prod hV bound integral hM hF
  refine ⟨P,B,hp₀,hb₀,pr,rp,dp,dr,bnd,?_⟩
  intro t ht b hb ht'
  obtain ⟨det,l,k,lim⟩ := e t ((p:ℝ)^(-b)) (by positivity)
    (Real.rpow_lt_one_of_one_lt_of_neg hp (neg_lt_zero.mpr hb)) ht'
  obtain ⟨E,N,rel,step,close⟩ := trace_transport_integral_compare A hq h hu hv f hf t ht hp hπ b hb ht'
  obtain ⟨w,hw⟩ := rel N le_rfl
  exact ⟨det,l,k,N,w,by rw [← hw]; exact lim E N step p b hp hb p hπ close⟩

end Q484.Crystal

