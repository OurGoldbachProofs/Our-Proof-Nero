import Q484.AddGauss.Origin
import Q484.Geometry.LocalExp
import Q484.TangentBase.Basis

open AlgebraicGeometry CategoryTheory Q484.Geometry Q484.Local Q484.TangentBase
open scoped CategoryTheory.MonObj

namespace Q484.AddGauss
attribute [local instance] chartAlgebra pointAnalyticTopology VectorExtension.ambientTopology

set_option maxHeartbeats 2200000 in
theorem transportAxis (p : ℕ) [Fact p.Prime]
    {K : Type} [Field K] (L : Type) [NontriviallyNormedField L] [CompleteSpace L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [Algebra K L]
    {A : AbelianVariety K} (E : VectorExtension A) {n : ℕ}
    (c : E.parameters (Fin n)) (hc : E.goodParameters c) (i : Fin n)
    {σ : Type*} [Fintype σ] {d : fieldSource L ⟶ ambientBase E.total L}
    (D : RegularChart (ambientBase E.total L) d σ) (hD : IsAffineOpen D.U)
    (w : σ → ℝ) (hw : ∀ j, 0 < w j)
    (genD : ∀ f : Γ((ambientBase E.total L).left, D.U),
      ∃ P : MvPolynomial σ L, MvPolynomial.aeval D.coord P = f) :
    ∃ (a : L → E.ambientPoints L)
      (δ : Γ((ambientBase E.total L).left,D.U) →+ Γ((ambientBase E.total L).left,D.U))
      (r : ℝ), 0 < r ∧ a 0 = 0 ∧ ContinuousAt a 0 ∧
      (∀ x y : L, ‖x‖ < r → ‖y‖ < r → a (x+y) = a x + a y) ∧
      HasDerivAt (E.ambientCoord c ∘ a) (Pi.single i 1) 0 ∧
      (∀ k : L, δ (algebraMap L Γ((ambientBase E.total L).left,D.U) k) = 0) ∧
      (∀ f g, δ (f*g) = δ f * g + f * δ g) ∧
      ∀ (y : E.ambientPoints L)
        (hy : pointSupport (ambientBase E.total L) (ambientAddEquiv E.total L y).toMul ∈ D.U),
      (∀ j, ‖D.evalK (ambientAddEquiv E.total L y).toMul hy j‖ ≤ w j) →
      ∀ z : L, ‖z‖ < r → ∃ hz : pointSupport (ambientBase E.total L)
        (ambientAddEquiv E.total L (y + a z)).toMul ∈ D.U,
        (∀ j, ‖D.evalK (ambientAddEquiv E.total L (y + a z)).toMul hz j‖ ≤ w j) ∧
        ∀ f, chartEvaluation D (ambientAddEquiv E.total L (y + a z)).toMul hz f =
          ∑' m : ℕ, chartEvaluation D (ambientAddEquiv E.total L y).toMul hy
            (algebraMap L Γ((ambientBase E.total L).left,D.U) (m.factorial : L)⁻¹ *
              δ^[m] f) * z ^ m := by
  letI := ambientBaseFinite E.total L
  letI := ambientBaseSeparated E.total L
  let t := ambientAddEquiv E.total L
  obtain ⟨b, δ, r, hr, h0, hcont, hadd, hconst, hleib, hb, hvel, receive⟩ :=
    parameterAxis p (Q484.TangentBase.baseChart L c) D hD (baseOrigin_one L E)
      (baseTangentBasis L c hc i) (local_norm p L).2.1 w hw genD
  refine ⟨t.symm ∘ b, δ, r, hr, by simp [h0],
    (E.ambientAddEquiv_symm_continuous L).continuousAt.comp hcont,
    ?_, ?_, hconst, hleib, ?_⟩
  · intro x y hx hy
    simp only [Function.comp_apply, hadd x y hx hy, map_add]
  · have eq : E.ambientCoord c ∘ (t.symm ∘ b) =
        fun z => (Q484.TangentBase.baseChart L c).evalK (b z).toMul (hb z) :=
      funext fun z => ambient_value L E c (b z).toMul (hb z)
    rw [eq]
    apply hasDerivAt_pi.mpr
    intro j
    rw [Pi.single_apply, ← baseTangentBasis_eval L c hc i j]
    exact hvel ((Q484.TangentBase.baseChart L c).coord j)
  · intro y hy bound z hz
    have eq : ambientAddEquiv E.total L (y + (t.symm ∘ b) z) =
        ambientAddEquiv E.total L y + b z := by
      rw [map_add, Function.comp_apply]
      exact congrArg (ambientAddEquiv E.total L y + ·) (t.apply_symm_apply (b z))
    rw [eq]
    exact receive (t y) hy bound z hz

end Q484.AddGauss
