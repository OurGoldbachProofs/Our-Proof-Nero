import Q484.Katz.FiniteGood
import Q484.Katz.FiniteFormula

namespace Q484.Katz.ModelData
variable {p : ℕ} [Fact p.Prime] {F : Type} [Field F]
    (G : ModelData F (PadicComplex p))

/-- The original short differential is retained. The separate scaling
only witnesses the existence of good reduction over the same finite field. -/
theorem formula_of_good_models (hp : 5 ≤ p)
    (mohajer : 5 ≤ p → ∀ L : IntermediateField ℚ_[p] (PadicComplex p),
      FiniteDimensional ℚ_[p] L → ∀ x y u : PadicComplex p,
      x ∈ L → y ∈ L → u ∈ L → u ≠ 0 →
      ‖u⁻¹ ^ 4 * x‖ ≤ 1 → ‖u⁻¹ ^ 6 * y‖ ≤ 1 →
      u⁻¹ ^ 12 * (x ^ 3 - 27 * y ^ 2) = 1 →
      G.ordinary (shortModel x y) →
      unitCoordinate (G.frobenius (shortModel x y)) (G.value (shortModel x y) / 12)) :
    G.formula := by
  intro x y hx hy ho
  letI := ho.1
  have hd := (shortModel x y).isUnit_Δ
  rw [shortModel_delta,isUnit_iff_ne_zero] at hd
  obtain ⟨L,u,hL,hxL,hyL,huL,h₄,h₆,hΔ⟩ := finite_good hp hx hy hd ho.2.1
  rw [Units.val_inv_eq_inv_val] at h₄ h₆ hΔ
  exact mohajer hp L hL x y u hxL hyL huL u.ne_zero h₄ h₆ hΔ ho

end Q484.Katz.ModelData
