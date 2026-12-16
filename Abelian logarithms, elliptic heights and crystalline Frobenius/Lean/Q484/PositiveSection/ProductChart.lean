import Q484.PositiveSection.ProductError
import Q484.PositiveSection.ProductDegree

open MvPolynomial
namespace Q484.PositiveSection

theorem product_chart {J σ ρ : Type} [Fintype J] (index : J → σ → ρ)
    {D : ℕ} {B T ε : ℝ} (hT : 1 ≤ T) (hε : 0 ≤ ε)
    {X : Type*} (z : X → ρ → ℂ) (f : J → X → ℂ) (good : X → Prop)
    (hf : ∀ j x, good x → ‖f j x‖ + ε ≤ T)
    (h : ∀ j, ∃ p : MvPolynomial σ ℂ, p.totalDegree ≤ D ∧
      (∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v p‖ ≤ B) ∧
      ∀ x, good x → ‖eval (z x ∘ index j) p - f j x‖ ≤ ε) :
    ∃ P : MvPolynomial ρ ℂ, P.totalDegree ≤ Fintype.card J * D ∧
      (∀ v, (∀ i, ‖v i‖ = 1) → ‖eval v P‖ ≤ B ^ Fintype.card J) ∧
      ∀ x, good x → ‖eval (z x) P - ∏ j, f j x‖ ≤
        (Fintype.card J : ℝ) * ε * T ^ Fintype.card J := by
  classical
  choose p hd hb he using h
  refine ⟨∏ j, rename (index j) (p j), totalDegree_rename_prod p index hd,
    norm_eval_rename_prod p index hb, ?_⟩
  intro x hx
  rw [eval_rename_prod]
  exact block_error hT hε (fun j => eval (z x ∘ index j) (p j)) (fun j => f j x)
    (fun j => hf j x hx) (fun j => he j x hx)

end Q484.PositiveSection
