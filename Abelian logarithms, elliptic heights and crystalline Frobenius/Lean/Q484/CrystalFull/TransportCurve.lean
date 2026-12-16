import Q484.Crystal.TraceTransportCurveSolutions
import Q484.Crystal.TraceTransportPowerSystem
import Q484.Crystal.TraceTransportConstantV
import Q484.CrystalFull.TransportRadius

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [NormedField K] [CompleteSpace K] [CharZero K]
    [IsUltrametricDist K] [Fintype σ]
    {p r : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R] [Algebra ℤ_[p] (traceTransportBall K)]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
    [IsAdicComplete (Ideal.span {(p:traceTransportBall K)}) (traceTransportBall K)]
set_option maxHeartbeats 9500000

/-- The relative Frobenius and connection come from the same long equation.
The remaining degree input concerns only the constant coefficient matrix. -/
theorem transport_curve_open_disk
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hq : 1 < p^r) (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)})
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (hv : ¬ IsUnit (p:traceTransportBall K))
    (f : R →+* K) (hf : ∀ x, ‖f x‖ ≤ 1) (inj : Function.Injective f)
    (hp : 1 < (p:ℝ)) (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    let h := trace_transport_power_related A r hq hc
    let D := (h.matrix hu).map constantCoeff
    let q := p^r
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    D.det ∣ (q:R) →
    ∃ V : Matrix (Fin 2) (Fin 2) K, (∀ i j, ‖V i j‖ ≤ 1) ∧
      V * D.map f = (q:K) • 1 ∧
    ∃ P B : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K),
      P.map constantCoeff = 1 ∧ B.map constantCoeff = 1 ∧ P * B = 1 ∧ B * P = 1 ∧
      (∀ i, P.map (pderiv i) = M i * P) ∧ (∀ i, B.map (pderiv i) = -(B * M i)) ∧
      (∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 ((q : ℝ) * d.degree) ∧
        ‖coeff d (B i j)‖ ≤ max 1 ((q : ℝ) * d.degree)) ∧
      ∀ (t : σ → K) (ht : ∀ i, ‖t i‖ < 1),
      (P.map (traceTransportValue t)).det = 1 ∧
      P.map (traceTransportValue t) * B.map (traceTransportValue t) = 1 ∧
      B.map (traceTransportValue t) * P.map (traceTransportValue t) = 1 ∧
      ∃ N : ℕ, ∃ l : TraceFrobRelated p (r*N) (A.map (traceIntegralEval f hf t ht))
        (A.map (traceIntegralConstant f hf)),
        ((q:K)⁻¹ • V)^N * (l.matrix hv).map (traceTransportBall K).subtype =
          B.map (traceTransportValue t) := by
  intro h D q M hd
  obtain ⟨V,hV,prod⟩ := trace_transport_constant_v_dvd D q hd f hf
  refine ⟨V,hV,prod,?_⟩
  have eq : ((h.matrix hu).map (MvPowerSeries.map f)).map constantCoeff = D.map f := by
    apply Matrix.ext
    intro i j
    change constantCoeff (MvPowerSeries.map f (h.matrix hu i j)) =
      f (constantCoeff (h.matrix hu i j))
    rw [constantCoeff_map]
  obtain ⟨hm,horiz⟩ := trace_transport_power_system A hu r hq f inj hc
  obtain ⟨P,B,p0,b0,pb,bp,dp,db,bnd,ev⟩ := trace_transport_curve_solutions
    A hq h hu hv f hf hp hπ M V hV (by rw [eq]; exact prod) hm horiz
  refine ⟨P,B,p0,b0,pb,bp,dp,db,bnd,?_⟩
  intro t ht
  obtain ⟨b,hb,htb⟩ := transport_open_radius p hp t ht
  exact ev t ht b hb htb

end Q484.Crystal
