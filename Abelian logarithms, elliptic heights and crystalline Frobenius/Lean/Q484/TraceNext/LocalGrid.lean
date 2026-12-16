import Q484.TraceNext.LocalLetters
import Q484.Upper.RegisterBox

namespace Q484.TraceNext
open Q484.Upper Q484.Tensor Q484.Smooth Q484.Compression Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

/-- A single choice of inclusion and projection for the whole alphabet.
Only singleton words are used to extract letter ranks from the grid. -/
theorem localGrid {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)
    (Z : Ξ → Matrix X X ℂ) (B tol bound b : ℝ) (err fee : ℕ)
    (hZ : ∀ l a c, ‖Z l a c‖ ≤ B)
    (split : ∀ l, ∃ L E : Matrix X X ℂ, Z l = u.U₀ l + L + E ∧ L.rank ≤ err ∧
      (∀ a c, ‖u.U₀ l a c‖ ≤ bound) ∧ ∀ a c, ‖E a c‖ ≤ tol)
    (hb : u.bound ≤ b) (hf : ∀ l, u.cost l ≤ fee) :
    let Y := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
      ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) ×
      (↥full → Fin (tileRows d₀ (∏ i, q i))))
    ∃ i : Matrix Y X ℂ, ∃ p : Matrix X Y ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ b) ∧ (∀ x y, ‖p x y‖ ≤ b) ∧
      ∃ V : Ξ → Matrix X X ℂ,
        (∀ l a c, entryApprox (B + tol) tol (Z l a c) (V l a c)) ∧
        (∀ l, (i * V l * p - repeatedBlock (↥full → Fin (tileRows d₀ (∏ j, q j)))
          (Matrix.blockDiagonal (u.M l))).rank ≤ err + fee) ∧
        (∀ l a c, ‖u.U₀ l a c‖ ≤ bound) := by
  intro Y
  obtain ⟨i,p,hip,hi,hp,hword⟩ := u.grid hb
  refine ⟨i,p,hip,hi,hp,localLetters Z u.U₀ i p
    (fun l => repeatedBlock (↥full → Fin (tileRows d₀ (∏ j, q j))) (Matrix.blockDiagonal (u.M l)))
    B tol bound err fee hZ split ?_⟩
  intro l
  apply le_trans _ (hf l)
  simpa using hword [l]

end Q484.TraceNext
