import Q484.Curve.AnalyticReparam
import Q484.Curve.AnalyticArcDerivative
import Q484.Curve.GenericParameterValue

namespace Q484.Curve
open Filter Topology

theorem arc_coordinate {F R L : Type} [Field F] [IsAlgClosed F] [CommRing R] [IsDomain R]
    [Algebra F R] [NontriviallyNormedField L] [CharZero L] [CompleteSpace L] [Algebra F L]
    (x : L → R →ₐ[F] L) (ha : ∀ a, AnalyticAt L (fun z => x z a) 0)
    (hk : Algebra.trdeg F (FractionRing R) ≤ 1) (s : R) (hs : Transcendental F (x 0 s))
    (t : R) (ht : deriv (fun z => x z t) 0 ≠ 0) :
    ∃ u v : L → L, u 0 = 0 ∧ v 0 = 0 ∧ u ∘ v =ᶠ[𝓝 0] id ∧
      AnalyticAt L v 0 ∧ deriv v 0 ≠ 0 ∧
      (∀ a, AnalyticAt L (fun z => x (u z) a) 0) ∧ Transcendental F (x (u 0) t) ∧
      (fun z => x (u z) t) =ᶠ[𝓝 0] fun z => x (u 0) t + z := by
  obtain ⟨u,_,hu,ha',hr,hl⟩ := analytic_reparam x ha t ht
  let v := fun z => x z t - x 0 t
  refine ⟨u,v,hu,sub_self _,hl,(ha t).sub analyticAt_const,?_,ha',?_,?_⟩
  · rwa [show deriv v 0 = deriv (fun z => x z t) 0 from
      ((ha t).differentiableAt.hasDerivAt.sub_const (x 0 t)).deriv]
  · rw [hu]
    apply generic_parameter_value_fraction (FractionRing R) (x 0) hk s hs t
    letI : Algebra R L := (x 0).toRingHom.toAlgebra
    obtain ⟨D,hD⟩ := analyticArcDerivative x ha
    exact ⟨D,by rw [hD]; exact ht⟩
  · rw [hu]
    exact hr

end Q484.Curve
