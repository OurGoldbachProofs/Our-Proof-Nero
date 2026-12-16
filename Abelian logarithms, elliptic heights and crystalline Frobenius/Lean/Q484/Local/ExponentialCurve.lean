import Q484.Local.GroupFlow
import Q484.Local.FlowVelocity
import Q484.Local.SeriesVelocity

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

set_option maxHeartbeats 600000 in
theorem exponentialCurve (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f) :
    ∃ (r : ℝ) (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U}),
      0 < r ∧ a 0 = ⟨e, C.he⟩ ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        (a (x+y)).val = (a x).val * (a y).val) ∧
      ∀ f : Γ(A.left, C.U), HasDerivAt (fun z => chartEvaluation C (a z).1 (a z).2 f)
        (Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f)) 0 := by
  let w := fun i => ‖C.evalK e C.he i‖ + 1
  have hw : ∀ i, 0 < w i := fun i => by unfold w; positivity
  obtain ⟨F, r, a, hf, hr, ha, add, series⟩ :=
    groupFlow p C hC he v ultra w hw (fun i => le_add_of_nonneg_right zero_le_one) gen
  refine ⟨r, a, hr, ha, add, fun f => ?_⟩
  have vel := seriesVelocity (series f)
  rw [← flowVelocity C hC he v F hf f]
  simpa only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, inv_one, mul_one] using vel

set_option maxHeartbeats 600000 in
theorem exponentialCurveAnalytic (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f) :
    ∃ (r : ℝ) (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U}),
      0 < r ∧ a 0 = ⟨e, C.he⟩ ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        (a (x+y)).val = (a x).val * (a y).val) ∧
      ∀ f : Γ(A.left, C.U), HasDerivAt (fun z => chartEvaluation C (a z).1 (a z).2 f)
        (Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f)) 0 ∧ AnalyticAt K (fun z => chartEvaluation C (a z).1 (a z).2 f) 0 := by
  let w := fun i => ‖C.evalK e C.he i‖ + 1
  have hw : ∀ i, 0 < w i := fun i => by unfold w; positivity
  obtain ⟨F, r, a, hf, hr, ha, add, series⟩ :=
    groupFlow p C hC he v ultra w hw (fun i => le_add_of_nonneg_right zero_le_one) gen
  refine ⟨r, a, hr, ha, add, fun f => ?_⟩
  refine ⟨?_, (series f).analyticAt⟩
  have vel := seriesVelocity (series f)
  rw [← flowVelocity C hC he v F hf f]
  simpa only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, inv_one, mul_one] using vel

end Q484.Local
