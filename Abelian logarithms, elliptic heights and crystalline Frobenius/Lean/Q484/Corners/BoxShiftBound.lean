import Q484.Compression.AssembleBox
import Q484.Compression.CorrectionBounds

namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem boxShift_bound (l : Ξ) (f : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ) (hl : u.letter l = .inl f) (M : ℝ) (hM : 0 ≤ M) (hf : ∀ i j, ‖f i j‖ ≤ M) (i j : X) :
    letI := u.finΛ
    letI := u.decΛ
    ‖u.U₀ l i j‖ ≤ (Fintype.card (((RetainedBox full m J × (↥full → u.Λ)) × W) ×
      (Fin k → Fin N)) : ℝ)^2 * u.a₁ * u.b₁ * M := by
  letI := u.finΛ
  letI := u.decΛ
  have hu := u.U₀_eq l
  dsimp only at hu ⊢
  rw [hl, boxAlphabet, Sum.elim_inl] at hu
  rw [hu]
  rw [mul_right_comm _ u.b₁ M]
  refine padded_entry_bound u.C _ u.R u.hc₁ ?_ u.hr₁ i j
  intro x y
  rw [Matrix.of_apply]
  split
  · exact hf _ _
  · simpa using hM

end Q484.Corners
