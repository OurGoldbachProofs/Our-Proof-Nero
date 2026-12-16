import Q484.Local.ExponentialCurve
import Q484.Local.Overlap

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
attribute [local instance] chartAlgebra

set_option maxHeartbeats 600000 in
theorem parameterCurveAnalytic (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
 :
    ∃ (r : ℝ) (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U}),
      0 < r ∧ a 0 = ⟨e, C.he⟩ ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        (a (x+y)).val = (a x).val * (a y).val) ∧
      ∀ f : Γ(A.left, C.U), HasDerivAt (fun z => chartEvaluation C (a z).1 (a z).2 f)
        (Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f)) 0 ∧
        AnalyticAt K (fun z => chartEvaluation C (a z).1 (a z).2 f) 0 := by
  obtain ⟨idx, hidx, V, hV, hv, _, gen⟩ :=
    affine_overlap C C (𝟙 A) e C.he (by simpa using C.he)
  obtain ⟨r, a, hr, ha, hadd, hvel⟩ := exponentialCurveAnalytic p V hV he v ultra gen
  let b : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U} :=
    fun z => ⟨(a z).val, hv (a z).property⟩
  have ha' : (a 0).val = e := by rw [ha]
  refine ⟨r, b, hr, Subtype.ext ha', hadd, fun f => ?_⟩
  have hp : V.U ≤ (𝟙 A.left) ⁻¹ᵁ C.U := by simpa using hv
  have heval : (fun z => chartEvaluation C (b z).1 (b z).2 f) =
      fun z => chartEvaluation V (a z).1 (a z).2 (chartRestriction V C (𝟙 A) hp f) := by
    funext z
    have h := DFunLike.congr_fun (chartEvaluation_restrict V C (𝟙 A) hp (a z).1 (a z).2) f
    simpa [b] using h.symm
  have hg : A.left.presheaf.germ V.U (pointSupport A e) V.he
      (chartRestriction V C (𝟙 A) hp f) =
      A.left.presheaf.germ C.U (pointSupport A e) C.he f := by
    change A.left.presheaf.germ V.U (pointSupport A e) V.he
      (Scheme.Hom.appLE (𝟙 A.left) C.U V.U hp f) = _
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
    exact A.left.presheaf.germ_res_apply (homOfLE hv) _ V.he f
  rw [heval, ← hg]
  exact hvel _

set_option maxHeartbeats 600000 in
theorem parameterCurve (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e : fieldSource K ⟶ A} (C : RegularChart A e ρ)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
 :
    ∃ (r : ℝ) (a : K → {x : fieldSource K ⟶ A // pointSupport A x ∈ C.U}),
      0 < r ∧ a 0 = ⟨e, C.he⟩ ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r →
        (a (x+y)).val = (a x).val * (a y).val) ∧
      ∀ f : Γ(A.left, C.U), HasDerivAt (fun z => chartEvaluation C (a z).1 (a z).2 f)
        (Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f)) 0 := by
  obtain ⟨r, a, hr, ha, hadd, hvel⟩ := parameterCurveAnalytic p C he v ultra
  exact ⟨r, a, hr, ha, hadd, fun f => (hvel f).1⟩

end Q484.Local

