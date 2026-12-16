import Q484.Local.GroupDerivative
import Q484.Local.TangentPoint
import Q484.Local.PointFlow

open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj

namespace Q484.Local
noncomputable section

attribute [local instance] chartAlgebra

variable {K : Type*} [NormedField K] {ρ : Type*} [Fintype ρ]
    {A : Over (Spec (.of K))} [GrpObj A] {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (hU : IsAffineOpen C.U)

def tangentOver (v : lieSpace A e) : dualFieldSource K ⟶ A :=
  Over.homMk (tangentPoint v) (tangentPoint_base v)

theorem tangentOver_zero (v : lieSpace A e) (he : e = 1) :
    dualFieldZero K ≫ tangentOver v = 1 := by
  apply Over.OverMorphism.ext
  exact (tangentPoint_zero v).trans (congrArg (fun z : fieldSource K ⟶ A => z.left) he)

/-- The vector field is determined by the given tangent vector through
the actual group operation over dual numbers. -/
theorem tangentFlow (p : ℕ) [Fact p.Prime] [CompleteSpace K] [CharZero K]
    [NormedAlgebra ℚ_[p] K] (he : e = 1) (v : lieSpace A e)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : ρ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f) :
    ∃ F : Γ(A.left, C.U) →ₐ[K] DualNumber Γ(A.left, C.U),
      (Spec.map (CommRingCat.ofHom F.toRingHom) ≫ hU.fromSpec =
        (dualTranslate (affineChartPoint C hU) (tangentOver v)).left) ∧
      (∀ a, (F a).fst = a) ∧
      ∃ δ : ℝ, 0 < δ ∧ ∀ (t : fieldSource K ⟶ A) (ht : pointSupport A t ∈ C.U),
        (∀ i, ‖C.evalK t ht i‖ ≤ w i) → ∀ y : K, ‖y‖ < δ →
        ∃ u : {u : fieldSource K ⟶ A // pointSupport A u ∈ C.U},
          (∀ i, ‖C.evalK u.val u.property i‖ ≤ w i) ∧
          ∀ f, chartEvaluation C u.val u.property f =
            ∑' n : ℕ, chartEvaluation C t ht ((fun a => (F a).snd)^[n] f) *
              (n.factorial : K)⁻¹ * y ^ n := by
  obtain ⟨F, hf, hz⟩ := dualGroupSections C hU (tangentOver v) (tangentOver_zero v he)
  let d := dualDerivative F hz
  have hl (a b : Γ(A.left, C.U)) : d (a*b) = d a * b + a * d b := by
    rw [d.leibniz, smul_eq_mul, smul_eq_mul, add_comm, mul_comm b]
  obtain ⟨δ, hd, h⟩ := regularPointFlow p C hU ultra w hw gen
    d.toLinearMap.toAddMonoidHom (fun a => d.map_algebraMap a) hl
  refine ⟨F, hf, hz, δ, hd, fun t ht hb y hy => ?_⟩
  obtain ⟨u, hu, _⟩ := h t ht hb y hy
  exact ⟨u, hu.1, hu.2.1⟩

end
end Q484.Local
