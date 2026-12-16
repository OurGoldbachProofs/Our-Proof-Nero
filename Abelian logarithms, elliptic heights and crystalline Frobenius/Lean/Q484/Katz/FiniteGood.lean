import Q484.Katz.FiniteInvariants
import Q484.Katz.FiniteUnits
import Q484.Katz.FiniteScaling
import Q484.Katz.Geometric
import Q484.Katz.ShortSix

namespace Q484.Katz
open WeierstrassCurve
variable {p : ℕ} [Fact p.Prime]

theorem finite_good (hp : 5 ≤ p) {x y : PadicComplex p}
    (hx : IsAlgebraic ℚ x) (hy : IsAlgebraic ℚ y)
    (hd : x ^ 3 - 27 * y ^ 2 ≠ 0) (good : potentialGood (shortModel x y)) :
    ∃ (L : IntermediateField ℚ_[p] (PadicComplex p)) (u : (PadicComplex p)ˣ),
      FiniteDimensional ℚ_[p] L ∧ x ∈ L ∧ y ∈ L ∧ (u : PadicComplex p) ∈ L ∧
      ‖((u⁻¹ : (PadicComplex p)ˣ) : PadicComplex p) ^ 4 * x‖ ≤ 1 ∧
      ‖((u⁻¹ : (PadicComplex p)ˣ) : PadicComplex p) ^ 6 * y‖ ≤ 1 ∧
      ((u⁻¹ : (PadicComplex p)ˣ) : PadicComplex p) ^ 12 *
        (x ^ 3 - 27 * y ^ 2) = 1 := by
  have a : IsAlgebraic ℚ (27 : PadicComplex p) := by
    have h : IsAlgebraic ℚ (algebraMap ℚ (PadicComplex p) (27 : ℚ)) :=
      isAlgebraic_algebraMap _
    simpa using h
  obtain ⟨u,hu,ha⟩ := algebraicScaling ((hx.pow 3).sub (a.mul (hy.pow 2))) hd
  let f : VariableChange (PadicComplex p) := ⟨u,0,0,0⟩
  obtain ⟨L,hL,hxL,hyL,huL,_⟩ := finiteModel f hx hy ha
    isAlgebraic_zero isAlgebraic_zero isAlgebraic_zero
  have hdu : ((u⁻¹ : (PadicComplex p)ˣ) : PadicComplex p) ^ 12 *
      (x ^ 3 - 27 * y ^ 2) = 1 := by rw [← hu,← mul_pow]; simp
  refine ⟨L,u,hL,hxL,hyL,huL,?_,?_,hdu⟩ <;>
    obtain ⟨e,h₁,h₂,h₃,h₄,h₆,hΔ⟩ := good <;>
    obtain ⟨c,d⟩ := finite_invariants _ h₁ h₂ h₃ h₄ h₆ <;>
    rw [variableChange_Δ,shortModel_delta,norm_mul,norm_pow] at hΔ <;>
    have hu' := congrArg norm hdu <;>
    rw [norm_mul,norm_pow,norm_one] at hu' <;>
    have hn := mul_right_cancel₀ (norm_ne_zero_iff.mpr hd) (hu'.trans hΔ.symm) <;>
    have he := (pow_left_inj₀ (norm_nonneg _) (norm_nonneg _) (by decide : (12:ℕ) ≠ 0)).mp hn
  · rw [variableChange_c₄,shortModel_c4,norm_mul,norm_pow,norm_mul,(finite_units hp).1,
      one_mul] at c
    rwa [norm_mul,norm_pow,he]
  · rw [variableChange_c₆,shortModel_c6,norm_mul,norm_pow,norm_mul,(finite_units hp).2.1,
      one_mul] at d
    rwa [norm_mul,norm_pow,he]

end Q484.Katz
