import Q484.Local.PointTopology
import Q484.Local.AnalyticFinSum
import Q484.Local.CurveAxis
import Q484.Local.CurveContinuous
import Q484.Geometry.ExpAnalytic
import Q484.Geometry.AnalyticOther

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.Geometry
attribute [local instance] chartAlgebra fieldPointTopology pointAnalyticTopology

set_option maxHeartbeats 1000000 in
theorem flowExpAll {K : Type*} [NontriviallyNormedField K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (hC : IsAffineOpen C.U)
    (he : e = 1) (v : Fin d → lieSpace A e)
    (hv : ∀ i, (fun j => Lie.eval A e (v i) (C.germ j)) = Pi.single i 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (_hzero : C.evalK e C.he = 0) :
    ∃ exp : (Fin d → K) → schemePoints A (fieldSource K), ContinuousAt exp 0 ∧ exp 0 = 0 ∧
      (∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0, exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
      HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id K (Fin d → K)) 0 ∧
      ∀ {b : ℕ} (B : RegularChart A e (Fin b)) (u : schemePoints A (fieldSource K) → Fin b → K),
        (∀ x hx, u (Additive.ofMul x) = B.evalK x hx) → AnalyticAt K (u ∘ exp) 0 := by
  obtain ⟨a, ha, ha0, _, hE0, hadd, axes, _⟩ :=
    parameter_curve_axes p C he v hv ultra t ht
  let c : Fin d → K → schemePoints A (fieldSource K) := fun i z => Additive.ofMul (a i z).1
  let b := fun i (z : Fin d → K) => a i (z i)
  have hb : ∀ i f, AnalyticAt K (fun z => chartEvaluation C (b i z).1 (b i z).2 f) 0 := by
    intro i f
    let πi := (ContinuousLinearMap.proj i : (Fin d → K) →L[K] K)
    have ho : AnalyticAt K (fun y => chartEvaluation C (a i y).1 (a i y).2 f)
        (πi 0) := by simpa only [map_zero] using ha i f
    exact ho.comp (πi.analyticAt 0)
  obtain ⟨u, hu0, hu, han⟩ := analyticFinSum C hC he Finset.univ b hb ha0
  have hcont : ContinuousAt (fun z => (Additive.ofMul (u z).1 :
      schemePoints A (fieldSource K))) 0 := by
    rw [ContinuousAt, pointAnalyticTopology, nhds_induced, tendsto_comap_iff]
    exact curveContinuous C hC u han
  have heq : (fun z => (Additive.ofMul (u z).1 : schemePoints A (fieldSource K))) =ᶠ[𝓝 0]
      expSum c := hu
  have other {b : ℕ} (B : RegularChart A e (Fin b)) (w : schemePoints A (fieldSource K) → Fin b → K)
      (hw : ∀ x hx, w (Additive.ofMul x) = B.evalK x hx) :
      AnalyticAt K (w ∘ expSum c) 0 := by
    apply (analyticOther C hC u hu0 han B w hw).congr
    exact heq.mono fun _ h => congrArg w h
  exact ⟨expSum c, hcont.congr_of_eventuallyEq heq.symm, hE0, hadd,
    (strictFDerivAt_of_axes _ (other C t ht) axes).hasFDerivAt, fun {_} B w hw => other B w hw⟩

set_option maxHeartbeats 700000 in
theorem flowExp {K : Type*} [NontriviallyNormedField K]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {d : ℕ}
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e (Fin d)) (hC : IsAffineOpen C.U)
    (he : e = 1) (v : Fin d → lieSpace A e)
    (hv : ∀ i, (fun j => Lie.eval A e (v i) (C.germ j)) = Pi.single i 1)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ x hx, t (Additive.ofMul x) = C.evalK x hx)
    (_hzero : C.evalK e C.he = 0) :
    ∃ exp : (Fin d → K) → schemePoints A (fieldSource K), ContinuousAt exp 0 ∧ exp 0 = 0 ∧
      (∀ᶠ z : (Fin d → K) × (Fin d → K) in 𝓝 0, exp (z.1 + z.2) = exp z.1 + exp z.2) ∧
      HasFDerivAt (t ∘ exp) (ContinuousLinearMap.id K (Fin d → K)) 0 ∧
      ∀ (B : RegularChart A e (Fin d)) (u : schemePoints A (fieldSource K) → Fin d → K),
        (∀ x hx, u (Additive.ofMul x) = B.evalK x hx) → AnalyticAt K (u ∘ exp) 0 := by
  obtain ⟨exp, hc, hz, ha, hd, h⟩ := flowExpAll p C hC he v hv ultra t ht _hzero
  exact ⟨exp, hc, hz, ha, hd, fun B u hu => h B u hu⟩

end Q484.Geometry
