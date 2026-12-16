import Q484.Crystal.TraceTransportPowerDeriv

namespace Q484.Crystal
open MvPowerSeries

theorem trace_transport_power_map {σ R K : Type*} [CommRing R] [CommRing K]
    (φ : R →+* K) (q : ℕ) (hq : 1 < q)
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ R))
    (F : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ R))
    (hM : ∀ i, (M i).trace = 0)
    (hF : ∀ i : σ, F.map (pderiv i) =
      (((q : MvPowerSeries σ R) * X i^(q-1)) •
        (M i).map (expand (σ := σ) (R := R) q (by omega))) * F - F * M i) :
    let M' := fun i => (M i).map (MvPowerSeries.map φ)
    let F' := F.map (MvPowerSeries.map φ)
    (∀ i, (M' i).trace = 0) ∧
    (∀ i : σ, F'.map (pderiv i) =
      (((q : MvPowerSeries σ K) * X i^(q-1)) •
        (M' i).map (expand (σ := σ) (R := K) q (by omega))) * F' - F' * M' i) := by
  intro M' F'
  constructor
  · intro i
    simpa only [M', Matrix.trace, Matrix.diag_apply, Matrix.map_apply, map_sum, map_zero]
      using congrArg (MvPowerSeries.map φ) (hM i)
  · intro i
    unfold F' M'
    rw [trace_transport_power_deriv_matrix, hF]
    apply Matrix.ext
    intro j k
    simp only [Matrix.map_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply,
      smul_eq_mul, map_sub, map_sum, map_mul, map_natCast, map_pow,
      MvPowerSeries.map_X, MvPowerSeries.map_expand]

end Q484.Crystal
