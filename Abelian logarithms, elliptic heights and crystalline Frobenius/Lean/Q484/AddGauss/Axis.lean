import Q484.Local.ReceivingFlow
import Q484.Local.ExponentialCurve

open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj

namespace Q484.AddGauss
attribute [local instance] chartAlgebra

set_option maxHeartbeats 1600000 in
theorem axis (p : ℕ) [Fact p.Prime]
    {K : Type*} [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] {ρ σ : Type*} [Fintype ρ] [Fintype σ]
    {A : Over (Spec (.of K))} [GrpObj A] [IsSeparated A.hom] [LocallyOfFiniteType A.hom]
    {e d : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hC : IsAffineOpen C.U)
    (D : RegularChart A d σ) (hD : IsAffineOpen D.U)
    (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : σ → ℝ) (hw : ∀ i, 0 < w i)
    (genC : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f)
    (genD : ∀ f : Γ(A.left, D.U), ∃ P : MvPolynomial σ K, MvPolynomial.aeval D.coord P = f) :
    ∃ (a : K → schemePoints A (fieldSource K)) (δ : Γ(A.left,D.U) →+ Γ(A.left,D.U))
      (r : ℝ), 0 < r ∧ a 0 = 0 ∧
      (∀ x y : K, ‖x‖ < r → ‖y‖ < r → a (x+y) = a x + a y) ∧
      (∀ k : K, δ (algebraMap K Γ(A.left,D.U) k) = 0) ∧
      (∀ f g, δ (f*g) = δ f * g + f * δ g) ∧
      ∃ hc : ∀ z, pointSupport A (a z).toMul ∈ C.U,
      (∀ f, HasDerivAt (fun z => chartEvaluation C (a z).toMul (hc z) f)
        (Lie.eval A e v (A.left.presheaf.germ C.U (pointSupport A e) C.he f)) 0 ∧
        AnalyticAt K (fun z => chartEvaluation C (a z).toMul (hc z) f) 0) ∧
      ∀ (y : schemePoints A (fieldSource K)) (hy : pointSupport A y.toMul ∈ D.U),
      (∀ i, ‖D.evalK y.toMul hy i‖ ≤ w i) →
      ∀ z : K, ‖z‖ < r → ∃ hz : pointSupport A (y + a z).toMul ∈ D.U,
        (∀ i, ‖D.evalK (y + a z).toMul hz i‖ ≤ w i) ∧
        ∀ f, chartEvaluation D (y + a z).toMul hz f =
          ∑' n : ℕ, chartEvaluation D y.toMul hy
            (algebraMap K Γ(A.left,D.U) (n.factorial : K)⁻¹ * δ^[n] f) * z ^ n := by
  let wc := fun i => ‖C.evalK e C.he i‖ + 1
  have hwc : ∀ i, 0 < wc i := fun i => by unfold wc; positivity
  obtain ⟨F, r, b, hf, hr, hb, add, series⟩ :=
    groupFlow p C hC he v ultra wc hwc (fun i => le_add_of_nonneg_right zero_le_one) genC
  obtain ⟨H, s, _, hH, hs, flow⟩ :=
    receivingFlow p C hC D hD he v ultra w hw genD F hf hr b series
  let der := dualDerivative H hH
  have hl (f g : Γ(A.left,D.U)) : der (f*g) = der f * g + f * der g := by
    rw [der.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm g]
  let a : K → schemePoints A (fieldSource K) := fun z => Additive.ofMul (b z).val
  refine ⟨a, der.toLinearMap.toAddMonoidHom, min r s, lt_min hr hs, ?_, ?_,
    fun k => der.map_algebraMap k, hl, fun z => (b z).property, ?_, ?_⟩
  · change (b 0).val = (1 : fieldSource K ⟶ A)
    rw [hb]
    exact he
  · intro x y hx hy
    exact congrArg Additive.ofMul
      (add x y (hx.trans_le (min_le_left _ _)) (hy.trans_le (min_le_left _ _)))
  · intro f
    refine ⟨?_, (series f).analyticAt⟩
    have vel := seriesVelocity (series f)
    rw [← flowVelocity C hC he v F hf f]
    simp only [Function.iterate_one, Nat.factorial_one, Nat.cast_one, inv_one, mul_one] at vel
    exact vel
  · intro y hy bound z hz
    have base : e ≫ pointTranslation y = y.toMul := by
      have eq : e = (0 : schemePoints A (fieldSource K)).toMul := he
      exact (congrArg (fun q : fieldSource K ⟶ A => q ≫ pointTranslation y) eq).trans
        ((pointTranslation_apply y 0).trans (congrArg Additive.toMul (add_zero y)))
    have atY := flow y
    rw [base] at atY
    have out := atY hy bound z hz
    have trans : (b z).val ≫ pointTranslation y = (y + a z).toMul :=
      pointTranslation_apply y (a z)
    rw [trans] at out
    obtain ⟨hu, hbnd, hval⟩ := out
    refine ⟨hu, hbnd, fun f => ?_⟩
    rw [hval]
    apply tsum_congr
    intro n
    rw [map_mul, AlgHom.commutes, mul_comm (algebraMap K K ((n.factorial : K)⁻¹))]
    rfl

end Q484.AddGauss
