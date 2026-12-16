import Q484.AddGauss.Axis
import Q484.Local.ParameterCurve
import Q484.Local.PointTopology
import Q484.Local.CurveContinuous

open Filter Topology
open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.AddGauss
attribute [local instance] chartAlgebra pointAnalyticTopology fieldPointTopology

set_option maxHeartbeats 1600000 in
theorem parameterAxis (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsCommMonObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ)
    (D : RegularChart A d σ) (hD : IsAffineOpen D.U)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (genD : ∀ f : Γ(A.left, D.U), ∃ P : MvPolynomial σ K, MvPolynomial.aeval D.coord P = f) :
    ∃ (a : K → schemePoints A (fieldSource K)) (δ : Γ(A.left,D.U) →+ Γ(A.left,D.U))
      (r : ℝ), 0 < r ∧ a 0 = 0 ∧ ContinuousAt a 0 ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r → a (x+y) = a x + a y) ∧
      (∀ k : K, δ (algebraMap K Γ(A.left,D.U) k) = 0) ∧
      (∀ f g, δ (f*g) = δ f * g + f * δ g) ∧
      ∃ hc : ∀ z, pointSupport A (a z).toMul ∈ C.U,
      (∀ f, HasDerivAt (fun z => chartEvaluation C (a z).toMul (hc z) f)
        (Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f)) 0) ∧
      ∀ (y : schemePoints A (fieldSource K)) (hy : pointSupport A y.toMul ∈ D.U),
      (∀ i, ‖D.evalK y.toMul hy i‖ ≤ w i) →
      ∀ z : K, ‖z‖ < r → ∃ hz : pointSupport A (y + a z).toMul ∈ D.U,
        (∀ i, ‖D.evalK (y + a z).toMul hz i‖ ≤ w i) ∧
        ∀ f, chartEvaluation D (y + a z).toMul hz f =
          ∑' n : ℕ, chartEvaluation D y.toMul hy
            (algebraMap K Γ(A.left,D.U) (n.factorial : K)⁻¹ * δ^[n] f) * z ^ n := by
  obtain ⟨idx, hidx, V, hV, hv, _, gen⟩ :=
    affine_overlap C C (𝟙 A) e C.he (by simpa using C.he)
  obtain ⟨a, δ, r, hr, h0, hadd, const, leib, ha, hvel, receive⟩ :=
    axis p V hV D hD he v ultra w hw gen genD
  refine ⟨a, δ, r, hr, h0, ?_, hadd, const, leib, fun z => hv (ha z), ?_, receive⟩
  · rw [ContinuousAt, pointAnalyticTopology, nhds_induced, tendsto_comap_iff]
    exact curveContinuous V hV (fun z : K => ⟨(a z).toMul, ha z⟩) (fun f => (hvel f).2)
  intro f
  have hp : V.U ≤ (𝟙 A.left) ⁻¹ᵁ C.U := by simpa using hv
  have heval : (fun z => chartEvaluation C (a z).toMul (hv (ha z)) f) =
      fun z => chartEvaluation V (a z).toMul (ha z) (chartRestriction V C (𝟙 A) hp f) := by
    funext z
    have h := DFunLike.congr_fun (chartEvaluation_restrict V C (𝟙 A) hp (a z).toMul (ha z)) f
    simpa using h.symm
  have hg : A.left.presheaf.germ V.U (pointSupport A e) V.he
      (chartRestriction V C (𝟙 A) hp f) =
      A.left.presheaf.germ C.U (pointSupport A e) C.he f := by
    change A.left.presheaf.germ V.U (pointSupport A e) V.he
      (Scheme.Hom.appLE (𝟙 A.left) C.U V.U hp f) = _
    simp only [Scheme.Hom.appLE, Scheme.Hom.id_app, Category.id_comp]
    exact A.left.presheaf.germ_res_apply (homOfLE hv) _ V.he f
  rw [heval, ← hg]
  exact (hvel _).1

end Q484.AddGauss

