import Q484.Mixed.ScaleSeries

namespace Q484.Mixed
open PowerSeries

theorem scaleWitness {K : Type} [Field K] (a : Kˣ) :
    ∃ (ev : PowerSeries K →ₐ[K] K) (z : (FractionRing (PowerSeries K))ˣ),
      ev.comp (scaleSeries a) = ev ∧
      (IsScalarTower.toAlgHom K (PowerSeries K) (FractionRing (PowerSeries K))).comp
        (scaleSeries a) = (scaleFraction a).comp
        (IsScalarTower.toAlgHom K (PowerSeries K) (FractionRing (PowerSeries K))) ∧
      Units.map (scaleFraction a).toMonoidHom z =
        z * Units.map (Algebra.ofId K (FractionRing (PowerSeries K))).toMonoidHom a := by
  let ev : PowerSeries K →ₐ[K] K :=
    { toRingHom := constantCoeff
      commutes' := fun k => by
        change constantCoeff (C k) = k
        simp }
  let j := algebraMap (PowerSeries K) (FractionRing (PowerSeries K))
  have hX : j X ≠ 0 := by
    intro h
    apply (show (X : PowerSeries K) ≠ 0 from X_ne_zero)
    exact IsFractionRing.injective (PowerSeries K) (FractionRing (PowerSeries K))
      (h.trans (map_zero j).symm)
  refine ⟨ev, Units.mk0 (j X) hX, ?_, ?_, ?_⟩
  · apply AlgHom.ext
    intro f
    exact scaleSeries_constantCoeff a f
  · apply AlgHom.ext
    intro f
    exact (scaleFraction_algebraMap a f).symm
  · apply Units.ext
    change scaleFraction a (j X) = j X * algebraMap K (FractionRing (PowerSeries K)) (a : K)
    unfold j
    rw [scaleFraction_algebraMap, scaleSeries_X, map_mul, mul_comm]
    exact congrArg (fun t => algebraMap (PowerSeries K) (FractionRing (PowerSeries K)) X * t)
      (IsScalarTower.algebraMap_apply K (PowerSeries K) (FractionRing (PowerSeries K)) (a : K)).symm

end Q484.Mixed
