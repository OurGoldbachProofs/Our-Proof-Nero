import Q484.Compression.AssembleCoset
import Q484.Compression.CorrectionBounds

namespace Q484.Corners
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

private theorem inl_entry_bound {Y : Type} [DecidableEq Y] {k N : ℕ} [NeZero N]
    (b : Fin k → ℤ) (i j : Y × (Fin k → Fin N)) :
    ‖blockShiftLetter N Y b i j‖ ≤ 1 := by
  simp only [blockShiftLetter, Matrix.submatrix_apply, Matrix.one_apply]
  split <;> simp

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : CosetInputs Ξ X D κ W k m J d₀ N full q)

theorem cosetShift_bound (l : Ξ) (b : Fin k → ℤ) (hl : u.letter l = .inl b) (i j : X) :
    letI := u.finΛ
    letI := u.decΛ
    ‖u.U₀ l i j‖ ≤ (Fintype.card (((RetainedBox full m J × (↥full → u.Λ)) × W) ×
      (Fin k → Fin N)) : ℝ)^2 * u.a₁ * u.b₁ := by
  letI := u.finΛ
  letI := u.decΛ
  have hu := u.U₀_eq l
  dsimp only at hu ⊢
  rw [hl, blockAlphabet, Sum.elim_inl] at hu
  rw [hu]
  simpa only [mul_one] using padded_entry_bound u.C (blockShiftLetter N _ b) u.R
    u.hc₁ (inl_entry_bound b) u.hr₁ i j

end Q484.Corners
