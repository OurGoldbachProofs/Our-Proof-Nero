import Q484.Local.ChartBridge
import Q484.Local.ChartFlow

open CategoryTheory AlgebraicGeometry Q484.Geometry

namespace Q484.Local

attribute [local instance] chartAlgebra

/-- Starting from a rational scheme point, the series gives a bounded
character on the section algebra and satisfies the two-step flow law. -/
theorem regularChartFlow (p : ℕ) [Fact p.Prime]
    {K : Type*} [NormedField K] [CompleteSpace K] [CharZero K] [NormedAlgebra ℚ_[p] K]
    {ρ : Type*} [Fintype ρ] {A : Over (Spec (.of K))} {e : fieldSource K ⟶ A}
    (C : RegularChart A e ρ) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    (w : ρ → ℝ) (hw : ∀ i, 0 < w i)
    (gen : ∀ f : Γ(A.left, C.U), ∃ P : MvPolynomial ρ K, MvPolynomial.aeval C.coord P = f)
    (D : Γ(A.left, C.U) →+ Γ(A.left, C.U))
    (constants : ∀ a : K, D (chartConstants C a) = 0)
    (leib : ∀ a b, D (a * b) = D a * b + a * D b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (t : fieldSource K ⟶ A) (ht : pointSupport A t ∈ C.U),
      (∀ i, ‖C.evalK t ht i‖ ≤ w i) →
      ∀ x y : K, ‖x‖ < δ → ‖y‖ < δ →
      ∃ g : Γ(A.left, C.U) →ₐ[K] K, (∀ i, ‖g (C.coord i)‖ ≤ w i) ∧
        (∀ f, g f = ∑' n : ℕ, sectionValue C.U (D^[n] f) t.left ht *
          (n.factorial : K)⁻¹ * y ^ n) ∧
        ∀ f, (∑' n : ℕ, g (D^[n] f) * (n.factorial : K)⁻¹ * x ^ n) =
          ∑' n : ℕ, sectionValue C.U (D^[n] f) t.left ht *
            (n.factorial : K)⁻¹ * (x+y) ^ n := by
  obtain ⟨δ, hd, flow⟩ := generatedChartFlow p ultra C.coord w hw gen D constants leib
  exact ⟨δ, hd, fun t ht => flow (chartEvaluation C t ht)⟩

end Q484.Local
