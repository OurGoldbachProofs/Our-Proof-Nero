import Q484.Crystal.TraceTransportCompleteChain
import Q484.Crystal.TraceTransportCompleteTrace
import Q484.Crystal.TraceTransportExpand

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R S σ : Type u} [CommRing R] [CommRing S] [Algebra ℚ S]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:MvPowerSeries σ R)}) (MvPowerSeries σ R)]
set_option maxHeartbeats 7500000

theorem trace_transport_power_horizontal
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hu : ¬ IsUnit (p:MvPowerSeries σ R)) (r : ℕ)
    (f : MvPowerSeries σ R →+* S) (hf : Function.Injective f)
    (hq : p^r ≠ 0)
    (hc : ∀ x : MvPowerSeries σ R,
      expand (p^r) hq x - x^(p^r) ∈ Ideal.span {(p:MvPowerSeries σ R)}) :
    let φ := (expand (σ := σ) (R := R) (p^r) hq).toRingHom
    let M := fun i : σ => traceCompleteConnection A hu
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])
    let J := Ideal.span {(p:MvPowerSeries σ R)}
    ∃ F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ R),
      (∀ n N : ℕ, ∀ P : TraceFrobAction (traceTransportPadicPD p (MvPowerSeries σ R ⧸ J^(n+1))) N
        (A.map (Ideal.Quotient.mk (J^(n+1)))) ((A.map φ).map (Ideal.Quotient.mk (J^(n+1)))) (p^r),
        F.map (Ideal.Quotient.mk (J^(n+1))) = P.matrix) ∧
      (∀ i, (M i).trace = 0) ∧
      ∀ i : σ, F.map (pderiv i) =
        ((((p^r:ℕ) : MvPowerSeries σ R)*X i^(p^r-1)) • (M i).map φ) * F - F * M i := by
  intro φ M J
  obtain ⟨F,red,hor⟩ := trace_transport_complete_horizontal A (A.map φ) hu r
    (hc A.a₁) (hc A.a₂) (hc A.a₃) (hc A.a₄) (hc A.a₆)
  refine ⟨F,red,fun i => trace_transport_complete_trace A hu _ f hf,?_⟩
  intro i
  let d := (pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p]
  have e := hor d
  rw [trace_transport_complete_chain A hu φ d _ (trace_pderiv_expand (p^r) hq i)] at e
  exact e

end Q484.Crystal
