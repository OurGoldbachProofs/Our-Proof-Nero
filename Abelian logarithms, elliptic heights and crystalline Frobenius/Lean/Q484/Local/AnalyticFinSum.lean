import Q484.Local.AnalyticAdd

open AlgebraicGeometry CategoryTheory Filter Topology Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

/-- A finite sum of pointed analytic chart germs stays in the same
identity chart near zero. The representing curve is total on E. -/
theorem analyticFinSum {K E κ : Type*} [NontriviallyNormedField K]
    [NormedAddCommGroup E] [NormedSpace K E]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (he : e = 1) (s : Finset κ)
    (a : κ → E → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U})
    (ha : ∀ i f, AnalyticAt K (fun z => chartEvaluation C (a i z).1 (a i z).2 f) 0)
    (ha0 : ∀ i, (a i 0).1 = e) :
    ∃ c : E → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U},
      (c 0).1 = e ∧
      (∀ᶠ z in 𝓝 0, (Additive.ofMul (c z).1 : schemePoints A (fieldSource K)) =
        ∑ i ∈ s, Additive.ofMul (a i z).1) ∧
      ∀ f, AnalyticAt K (fun z => chartEvaluation C (c z).1 (c z).2 f) 0 := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨fun _ => ⟨e, C.he⟩, rfl, Eventually.of_forall ?_, fun _ => analyticAt_const⟩
    intro z
    rw [Finset.sum_empty]
    exact congrArg Additive.ofMul he
  | @insert i s hi ih =>
    obtain ⟨b, hb0, hb, hb'⟩ := ih
    have hbase : (a i 0).1 * (b 0).1 = e := by rw [ha0, hb0, he, one_mul]
    have hm : pointSupport A ((a i 0).1 * (b 0).1) ∈ C.U := by
      rw [hbase]
      exact C.he
    obtain ⟨c, hc, hc'⟩ := analyticAdd C hC (a i) b (ha i) hb' hm
    refine ⟨c, hc.self_of_nhds.trans hbase, ?_, hc'⟩
    filter_upwards [hc, hb] with z hcz hbz
    rw [hcz, Finset.sum_insert hi, ← hbz]
    rfl

end Q484.Local
