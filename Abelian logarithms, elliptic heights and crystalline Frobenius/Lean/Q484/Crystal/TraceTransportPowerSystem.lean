import Q484.Crystal.TraceTransportPowerModel
import Q484.Crystal.TraceTransportRelated

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [NormedField K] [CharZero K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
set_option maxHeartbeats 8500000

theorem trace_transport_power_related
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) (r : ℕ) (hq : 1 < p^r)
    (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)}) :
    TraceFrobRelated p r A (A.map (expand (p^r) (by omega)).toRingHom) := by
  have e := trace_transport_power_congr (σ := σ) (Fact.out : p.Prime) r hc
  exact ⟨e A.a₁,e A.a₂,e A.a₃,e A.a₄,e A.a₆⟩

theorem trace_transport_power_system
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (r : ℕ) (hq : 1 < p^r)
    (f : R →+* K) (hf : Function.Injective f)
    (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)}) :
    let h := trace_transport_power_related A r hq hc
    let F := (h.matrix hu).map (MvPowerSeries.map f)
    let M := fun i : σ => (traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])).map
        (MvPowerSeries.map f)
    (∀ i, (M i).trace = 0) ∧
      ∀ i : σ, F.map (pderiv i) =
        ((((p^r:ℕ) : MvPowerSeries σ K)*X i^(p^r-1)) •
          (M i).map (expand (σ := σ) (R := K) (p^r) (by omega))) * F - F * M i := by
  intro h F M
  let L := fun i : σ => traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])
  obtain ⟨G,red,hM,hF⟩ := trace_transport_power_horizontal A hu r (MvPowerSeries.map f)
    (trace_transport_power_map_injective f hf) (by omega)
    (trace_transport_power_congr (Fact.out : p.Prime) r hc)
  have e : G = h.matrix hu := (trace_transport_complete_frob A _ hu r
    h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).unique red
      (trace_complete_frob_reduce A _ hu r h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2)
  rw [e] at hF
  exact trace_transport_power_map f (p^r) hq L (h.matrix hu) hM hF

end Q484.Crystal
