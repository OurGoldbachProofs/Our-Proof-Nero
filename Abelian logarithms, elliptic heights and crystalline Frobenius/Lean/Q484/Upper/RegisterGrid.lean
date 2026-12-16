import Q484.Compression.AssembleGlobal

namespace Q484.Upper
open Q484.Smooth Q484.Tensor Q484.Readout Q484.Compression
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3500000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}

structure RegisterGrid (Ξ X D κ W : Type) (k m J d₀ N : ℕ) (full : Finset σ)
    (q : Fin n₀ → ℕ) [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] where
  U₀ : Ξ → Matrix X X ℂ
  M : Ξ → ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D)) →
    Matrix (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N)))
      (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ℂ
  cost : Ξ → ℕ
  bound : ℝ
  grid : ∀ {b : ℝ}, bound ≤ b →
    let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) × ((↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D))) × (↥full → Fin (tileRows d₀ (∏ i, q i))))
    ∃ i : Matrix Y' X ℂ, ∃ p : Matrix X Y' ℂ, p * i = 1 ∧
      (∀ x y, ‖i x y‖ ≤ b) ∧ (∀ x y, ‖p x y‖ ≤ b) ∧
      ∀ w : List Ξ, (i * (w.map U₀).prod * p -
        repeatedBlock (↥full → Fin (tileRows d₀ (∏ i, q i))) (Matrix.blockDiagonal
          (fun φ => (w.map fun l => M l φ).prod))).rank ≤
        (if w.isEmpty then Fintype.card Y' - Fintype.card X else 0) + (w.map cost).sum

noncomputable def registerGlobal {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ}
    {q : Fin n₀ → ℕ} [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : GlobalInputs Ξ X D κ W k m J d₀ N full q) :
    RegisterGrid Ξ X D κ W k m J d₀ N full q :=
  ⟨u.U₀, u.M, u.cost, u.bound, fun {_} h => u.grid h⟩

end Q484.Upper
