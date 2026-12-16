import Q484.Compression.CorrectionBounds
import Q484.Compression.ProductBounds
import Q484.Compression.ProductChain

namespace Q484.Compression

variable {J L S E : Type*} [Fintype J] [DecidableEq J]
    {X Y : J → Type*} [∀ j, Fintype (X j)] [∀ j, DecidableEq (X j)]
    [∀ j, Fintype (Y j)] [∀ j, DecidableEq (Y j)]

set_option maxHeartbeats 1000000 in
theorem bounded_select_chain
    (B : L → ∀ j, Matrix (X j) (X j) ℂ)
    (d : L → ∀ j, Y j → ℂ) (r : L → J → ℕ)
    (I P : J → ℝ) (A B0 C D : ℝ)
    (h : ∀ j, ∃ i : Matrix (Y j) (X j) ℂ, ∃ p : Matrix (X j) (Y j) ℂ,
      p * i = 1 ∧ (∀ x y, ‖i x y‖ ≤ I j) ∧ (∀ x y, ‖p x y‖ ≤ P j) ∧
      ∀ l, (i * B l j * p - Matrix.diagonal (d l j)).rank ≤ r l j)
    (terms : S → List (ℂ × List L))
    (out : Matrix E (∀ j, X j) ℂ) (input : Matrix (∀ j, X j) E ℂ) :
    let cost := fun l => ∑ j, r l j * ∏ k ∈ Finset.univ.erase j, Fintype.card (Y k)
    let original := fun s => station (fun l => piMatrix (B l)) (terms s)
    let main := fun s => station
      (fun l => Matrix.diagonal (fun y : ∀ j, Y j => ∏ j, d l j (y j))) (terms s)
    (∀ e x, ‖out e x‖ ≤ A) → (∀ x e, ‖input x e‖ ≤ B0) →
    (∀ s x y, ‖original s x y‖ ≤ C) → (∀ s x y, ‖main s x y‖ ≤ D) →
    ∃ left : Matrix E (∀ j, Y j) ℂ, ∃ right : Matrix (∀ j, Y j) E ℂ,
    ∃ correction : S → Matrix (∀ j, Y j) (∀ j, Y j) ℂ,
    (∀ e y, ‖left e y‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * (A * ∏ j, P j)) ∧
    (∀ y e, ‖right y e‖ ≤ (∏ j, (Fintype.card (X j) : ℝ)) * ((∏ j, I j) * B0)) ∧
    (∀ s x y, ‖correction s x y‖ ≤
      (Fintype.card (∀ j, X j) : ℝ)^2 * (∏ j, I j) * C * (∏ j, P j) + D) ∧
    (∀ s, (correction s).rank ≤
      ((terms s).map fun t => if t.2.isEmpty then
        Fintype.card (∀ j, Y j) - Fintype.card (∀ j, X j) else 0).sum +
      ((terms s).map fun t => (t.2.map cost).sum).sum) ∧
    ∀ w : List S, left * (w.map fun s => main s + correction s).prod * right =
      out * (w.map original).prod * input := by
  intro cost original main
  intro ho hu hc hd
  choose i p hp hi hq hb using h
  obtain ⟨hl,hright⟩ := product_endpoint_bounds hi hq ho hu
  obtain ⟨hr,hw⟩ := product_chain i p hp B d r (fun l j => hb j l) terms out input
  refine ⟨out * piMatrix p, piMatrix i * input,
    fun s => piMatrix i * original s * piMatrix p - main s, hl, hright, ?_, hr, ?_⟩
  · intro s
    exact correction_entry_bound _ _ _ _ (piMatrix_norm_le hi) (hc s)
      (piMatrix_norm_le hq) (hd s)
  intro w
  have e (s : S) : main s + (piMatrix i * original s * piMatrix p - main s) =
      piMatrix i * original s * piMatrix p := by abel
  simp only [e]
  exact hw w

end Q484.Compression

