import Q484.Crystal.TraceTransportPowerHorizontal
import Q484.Crystal.TraceTransportPowerMap
import Q484.Crystal.TraceTransportPowerCongr
import Q484.Crystal.TraceTransportPowerComplete

namespace Q484.Crystal
open MvPowerSeries
universe u
variable {R K σ : Type u} [CommRing R] [NormedField K] [CharZero K]
    {p : ℕ} [Fact p.Prime] [Algebra ℤ_[p] R]
    [IsAdicComplete (Ideal.span {(p:R)}) R]
set_option maxHeartbeats 8500000

theorem trace_transport_power_model
    (A : WeierstrassCurve.Affine (MvPowerSeries σ R)) [A.IsElliptic]
    (hu : ¬ IsUnit (p:R)) (r : ℕ) (hq : 1 < p^r)
    (f : R →+* K) (hf : Function.Injective f) (hint : ∀ x, ‖f x‖ ≤ 1)
    (hc : ∀ x : R, x^(p^r)-x ∈ Ideal.span {(p:R)}) :
    let φ := (expand (σ := σ) (R := R) (p^r) (by omega)).toRingHom
    let J := Ideal.span {(p:MvPowerSeries σ R)}
    ∃ (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ R))
      (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ R)),
      (∀ n N : ℕ, ∀ P : TraceFrobAction (traceTransportPadicPD p (MvPowerSeries σ R ⧸ J^(n+1))) N
        (A.map (Ideal.Quotient.mk (J^(n+1)))) ((A.map φ).map (Ideal.Quotient.mk (J^(n+1)))) (p^r),
        F.map (Ideal.Quotient.mk (J^(n+1))) = P.matrix) ∧
      (∀ (i : σ) (n : ℕ) (h : ¬ IsUnit (p:MvPowerSeries σ R)),
        (M i).map (Ideal.Quotient.mk (J^(n+1))) = traceLevelConnection A h
          ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p]) n) ∧
      let G := F.map (MvPowerSeries.map f)
      let L := fun i => (M i).map (MvPowerSeries.map f)
      (∀ i j d, ‖coeff d (G i j)‖ ≤ 1) ∧
      (∀ i, (L i).trace = 0) ∧
      ∀ i : σ, G.map (pderiv i) =
        ((((p^r:ℕ) : MvPowerSeries σ K)*X i^(p^r-1)) •
          (L i).map (expand (σ := σ) (R := K) (p^r) (by omega))) * G - G * L i := by
  intro φ J
  letI := trace_transport_power_complete R σ p
  have hp : ¬ IsUnit (p:MvPowerSeries σ R) := fun he => hu
    (by simpa only [map_natCast] using he.map (constantCoeff (σ := σ) (R := R)))
  let M := fun i : σ => traceCompleteConnection A hp
      ((pderiv i : Derivation R (MvPowerSeries σ R) (MvPowerSeries σ R)).restrictScalars ℤ_[p])
  obtain ⟨F,red,hM,hF⟩ := trace_transport_power_horizontal A hp r (MvPowerSeries.map f)
    (trace_transport_power_map_injective f hf) (by omega)
    (trace_transport_power_congr (Fact.out : p.Prime) r hc)
  refine ⟨F,M,red,fun i n _ => trace_complete_connection_reduce A hp _ n,?_,?_⟩
  · intro i j d
    rw [Matrix.map_apply,coeff_map]
    exact hint _
  · exact trace_transport_power_map f (p^r) hq M F hM hF

end Q484.Crystal
