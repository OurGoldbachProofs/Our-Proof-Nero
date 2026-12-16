import Q484.Local.AnalyticFinSum
import Q484.Local.AnalyticPi
import Q484.Geometry.ExpSum

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

set_option maxHeartbeats 800000 in
theorem analyticExpSum {K : Type*} [NontriviallyNormedField K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (he : e = 1) {d : ℕ}
    (a : Fin d → K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (ha : ∀ i f, AnalyticAt K (fun z => chartEvaluation C (a i z).1 (a i z).2 f) 0)
    (ha0 : ∀ i, (a i 0).1 = e)
    (t : schemePoints A (fieldSource K) → Fin d → K)
    (ht : ∀ j, ∃ f : Γ(A.left, C.U), ∀ x hx,
      t (Additive.ofMul x) j = chartEvaluation C x hx f) :
    AnalyticAt K (t ∘ expSum (fun i z => (Additive.ofMul (a i z).1 :
      schemePoints A (fieldSource K)))) 0 := by
  let b := fun i (z : Fin d → K) => a i (z i)
  have hb : ∀ i f, AnalyticAt K (fun z => chartEvaluation C (b i z).1 (b i z).2 f) 0 := by
    intro i f
    let πi := (ContinuousLinearMap.proj i : (Fin d → K) →L[K] K)
    have ho : AnalyticAt K (fun y => chartEvaluation C (a i y).1 (a i y).2 f)
        (πi 0) := by simpa only [map_zero] using ha i f
    exact ho.comp (πi.analyticAt 0)
  obtain ⟨c, _, hc, han⟩ := analyticFinSum C hC he Finset.univ b hb ha0
  apply analyticAtFinPi
  intro j
  obtain ⟨f, hf⟩ := ht j
  apply (han f).congr
  filter_upwards [hc] with z hz
  exact (hf _ (c z).2).symm.trans (congrArg (fun x => t x j) hz)

end Q484.Local

