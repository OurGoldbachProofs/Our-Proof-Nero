import Q484.PositiveSection.ProductChart
import Q484.Readout.CorrectedCharacterJet

namespace Q484.Readout
open MvPolynomial Q484.PositiveSection

theorem gridCharacterTrace {σ ρ X I : Type} [Fintype I] (κ : σ → ρ)
    {M D : ℕ} {B T H : ℝ} (hT : 1 ≤ T) (hH : 0 ≤ H)
    (z : X → Unit ⊕ (I × ρ) → ℂ) (f : I → X → ℂ) (good : X → Prop)
    (hf : ∀ j x, good x → ‖f j x‖ + H * (1 / 2 : ℝ)^M ≤ T)
    (h : ∀ j, ∃ p : MvPolynomial σ ℂ, p.totalDegree ≤ D ∧
      (∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v p‖ ≤ B) ∧
      ∀ x, good x → ‖eval (fun l => z x (.inr (j, κ l))) p - f j x‖ ≤ H * (1 / 2 : ℝ)^M)
    (δ : ℂ) :
    ∃ P : MvPolynomial (Unit ⊕ (I × ρ)) ℂ,
      P.totalDegree + M * (additiveCorrection (σ := I × ρ) δ).totalDegree ≤ Fintype.card I * D + M ∧
      (∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v P‖ ≤ B ^ Fintype.card I) ∧
      ∀ x, good x → ‖eval (z x) P - ∏ j, f j x‖ ≤
        ((Fintype.card I : ℝ) * H * T ^ Fintype.card I) * (1 / 2 : ℝ)^M := by
  obtain ⟨P,hd,hb,he⟩ := product_chart (fun j l => Sum.inr (j,κ l))
    hT (by positivity : 0 ≤ H * (1 / 2 : ℝ)^M) z f good hf h
  refine ⟨P,Nat.add_le_add hd ?_,hb,?_⟩
  · simpa only [Nat.mul_one] using Nat.mul_le_mul_left M (additiveCorrection_degree (σ := I × ρ) δ)
  · intro x hx
    exact (he x hx).trans_eq (by ring)

end Q484.Readout
