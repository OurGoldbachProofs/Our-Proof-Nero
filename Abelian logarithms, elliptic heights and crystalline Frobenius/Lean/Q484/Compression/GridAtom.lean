import Q484.Compression.AtomPhase
import Q484.Smooth.GridCoefficient

namespace Q484.Compression
open Q484.Smooth Q484.Readout

variable {σ Λ W κ : Type} [Fintype σ] [DecidableEq σ]
    [Fintype Λ] [DecidableEq Λ] {n k N : ℕ} [NeZero N]

theorem grid_atom (full : Finset σ) (key : Fin n ↪ (Fin k → κ))
    (v : ↥full → Λ → Fin n → ZMod N) (B : ↥full → Fin n → ℂ)
    (δ : W → (Fin k → κ) → ↥full → Fin n → ℤ)
    (proper : W → (Fin k → κ) → σ → ℂ) (c : W → (Fin k → κ) → ℂ)
    (hδ : ∀ w p, δ w (key p) = fun _ => -(Pi.single p 1 : Fin n → ℤ))
    (hp : ∀ w p, proper w (key p) = 0) (hc : ∀ w p, c w (key p) = 0) :
    let V := fun w a => atomPhase full (gridLabelA full v) (gridLabelB full B)
      (δ w a) (proper w a) (c w a)
    gridCoefficient full key v B V = V := by
  intro V
  funext w a
  by_cases h : ∃ p, key p = a
  · obtain ⟨p,rfl⟩ := h
    unfold gridCoefficient
    rw [key.injective.extend_apply, grid_label_direction]
    unfold V
    rw [hδ, hp, hc, atom_direction]
  · simp [gridCoefficient, Function.extend, h]

end Q484.Compression


