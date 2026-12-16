import Q484.Local.PointTopology
import Q484.Local.ParameterContinuous
import Q484.Local.ParameterInjective
import Q484.Local.AnalyticExpSum
import Q484.Local.CurveAxis
import Q484.Local.CurveContinuous
import Q484.Geometry.FlowCoordinates

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra fieldPointTopology

noncomputable section

variable {K : Type*} [NontriviallyNormedField K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]

attribute [local instance] pointAnalyticTopology

set_option maxHeartbeats 1000000 in
theorem flowInverse (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (hC : IsAffineOpen C.U)
    (he : e = 1) (v : Fin d → lieSpace A e)
    (hv : ∀ i, (fun j => Lie.eval A e (v i) (C.germ j)) = Pi.single i 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (hzero : C.evalK e C.he = 0)
    (h : RingHom.ker (chartEvaluation C e C.he).toRingHom ≤
      Ideal.span (Set.range (parameterDiff (chartEvaluation C e C.he) C.coord)) ⊔
        (RingHom.ker (chartEvaluation C e C.he).toRingHom) ^ 2) :
    ∃ s : (Fin d → K) → schemePoints A (fieldSource K), ContinuousAt s 0 ∧ s 0 = 0 ∧
      (∀ᶠ x in 𝓝 (0 : schemePoints A (fieldSource K)), s (t x) = x) ∧
      (∀ᶠ x in 𝓝 (0 : Fin d → K), t (s x) = x) ∧
      AnalyticAt K (fun z : (Fin d → K) × (Fin d → K) => t (s z.1 + s z.2)) 0 ∧
      AnalyticAt K (fun x : Fin d → K => t (-s x)) 0 := by
  obtain ⟨a, ha, ha0, _, hE0, hadd, axes, _⟩ :=
    parameter_curve_axes p C he v hv ultra t ht
  let c : Fin d → K → schemePoints A (fieldSource K) := fun i z => Additive.ofMul (a i z).1
  have hg := analyticExpSum C hC he a ha ha0 t (fun j =>
    ⟨C.coord j, fun x hx => congrFun (ht x hx) j⟩)
  have ht0 : t 0 = 0 := (congrArg (fun q : fieldSource K ⟶ A =>
    t (Additive.ofMul q)) he.symm).trans ((ht e C.he).trans hzero)
  refine analytic_coordinates_of_flow (expSum c) t ?_ hE0 (parameter_continuous C he t ht)
    ht0 (parameterInjective C hC he t ht h) hadd hg axes
  let b := fun i (z : Fin d → K) => a i (z i)
  have hb : ∀ i f, AnalyticAt K (fun z => chartEvaluation C (b i z).1 (b i z).2 f) 0 := by
    intro i f
    let πi := (ContinuousLinearMap.proj i : (Fin d → K) →L[K] K)
    have ho : AnalyticAt K (fun y => chartEvaluation C (a i y).1 (a i y).2 f)
        (πi 0) := by simpa only [map_zero] using ha i f
    exact ho.comp (πi.analyticAt 0)
  obtain ⟨u, _, hu, han⟩ := analyticFinSum C hC he Finset.univ b hb ha0
  have hcont : ContinuousAt (fun z => (Additive.ofMul (u z).1 :
      schemePoints A (fieldSource K))) 0 := by
    rw [ContinuousAt, pointAnalyticTopology, nhds_induced, tendsto_comap_iff]
    exact curveContinuous C hC u han
  have heq : (fun z => (Additive.ofMul (u z).1 : schemePoints A (fieldSource K))) =ᶠ[𝓝 0]
      expSum c := hu
  exact hcont.congr_of_eventuallyEq heq.symm

end
end Q484.Local


