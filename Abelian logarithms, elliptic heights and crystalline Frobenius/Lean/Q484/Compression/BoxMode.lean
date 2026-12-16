import Q484.Compression.AssembleBox

noncomputable section
namespace Q484.Compression.BoxInputs
open Q484.Smooth Q484.Tensor Q484.Readout
open scoped Kronecker Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 3100000
set_option maxRecDepth 8192

variable {σ : Type} [Fintype σ] [DecidableEq σ] {n₀ : ℕ}
    {Ξ X D κ W : Type} {k m J d₀ N : ℕ} {full : Finset σ} {q : Fin n₀ → ℕ}
    [Fintype X] [DecidableEq X] [Fintype D] [DecidableEq D]
    [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
    [∀ i, NeZero (N * q i)] (u : BoxInputs Ξ X D κ W k m J d₀ N full q)

theorem M_inl (ξ : Ξ) (L : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ)
    (h : u.letter ξ = .inl L)
    (a : (↥full → AddChar (faceBox (fun i => N * q i)) ℂ) × (↥full → D)) :
    u.M ξ a = (1 : Matrix (JetIndex (fullᶜ).card J) (JetIndex (fullᶜ).card J) ℂ) ⊗ₖ L := by
  have hz : signedFaceShift (fun i => N * q i) (0 : Fin n₀ → ℤ) = 0 := by
    funext i
    simp [signedFaceShift]
  ext i j
  simp only [M, data, cosetLetter, Matrix.submatrix_apply, h, Sum.elim_inl,
    Finset.sum_singleton, hz, neg_zero, AddChar.map_zero_eq_one, one_mul,
    Finset.prod_const_one, one_smul]
  simp [Matrix.kronecker_apply, Matrix.one_apply]

theorem M_inl_bound (ξ : Ξ) (L : Matrix (W × (Fin k → Fin N)) (W × (Fin k → Fin N)) ℂ)
    (h : u.letter ξ = .inl L) (B : ℝ) (hL : ∀ i j, ‖L i j‖ ≤ B) :
    ∀ a i j, ‖u.M ξ a i j‖ ≤ B := by
  intro a i j
  rw [u.M_inl ξ L h a, Matrix.kronecker_apply, Matrix.one_apply]
  split
  · rw [one_mul]
    exact hL _ _
  · rw [zero_mul, norm_zero]
    exact (norm_nonneg _).trans (hL i.2 j.2)

end Q484.Compression.BoxInputs
