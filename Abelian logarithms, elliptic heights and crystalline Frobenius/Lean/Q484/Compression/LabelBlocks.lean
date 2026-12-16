import Q484.Compression.LabelPhase
import Q484.Compression.LabelSplit
import Q484.Compression.ProductBlocks
import Q484.Compression.MarkedGrid

noncomputable section
namespace Q484.Compression
open Q484.Smooth
open scoped Kronecker Classical

variable {σ Λ D ι τ η : Type*} [Fintype σ] [DecidableEq σ] [DecidableEq ι]
  [DecidableEq Λ] [DecidableEq D] [DecidableEq η] [Fintype τ] [DecidableEq τ]
  {N : ℕ} [NeZero N] (H : AddSubgroup (τ → ZMod N)) [Fintype H]

set_option synthInstance.maxSize 1024
set_option maxHeartbeats 600000

theorem label_blocks (full : Finset σ) (m J : ℕ) (e : Λ ≃ D × H)
    (u : η → (↥full → Λ) → ℂ × (σ → ℂ))
    (S : Finset (Finset ι)) (E : Matrix ↥S σ ℂ) (r : η → ι → ℂ)
    (c : η → (↥full → D) → ↥full → ℂ) (δ : η → ↥full → τ → ℤ)
    (h : ∀ k l, (u k l).2 = phaseCoordinates S E (r k))
    (hc : ∀ k l, Complex.exp (u k l).1 =
      ∏ j, c k (fun j => (e (l j)).1) j * gridLabel H (δ k j) (e (l j)).2) :
    let f := ((labelSplit full m J e).prodCongr (Equiv.refl η)).trans
      (Equiv.prodAssoc _ _ η)
    Matrix.blockDiagonal (fun k => labelAction full m J (u k)) =
      (Matrix.blockDiagonal (fun p : (↥full → D) × η =>
        Matrix.diagonal (fun t : ↥full → H => ∏ j, c p.2 p.1 j * gridLabel H (δ p.2 j) (t j)) ⊗ₖ
          retainedMatrix full m J (polyMul (phaseCoupling (J + full.card*(m-1))
            expWeight (phase S (rowForm E) (r p.2)))))).submatrix f f := by
  intro f
  let χ := fun k d (t : ↥full → H) => ∏ j, c k d j * gridLabel H (δ k j) (t j)
  let A := fun k => retainedMatrix full m J (polyMul (phaseCoupling (J + full.card*(m-1))
    expWeight (phase S (rowForm E) (r k))))
  refine product_blocks (labelSplit full m J e) _ (fun k d => Matrix.diagonal (χ k d) ⊗ₖ A k) ?_
  intro k
  rw [labelAction_phase full m J (u k) S E (r k) (h k)]
  simp only [hc]
  exact labelSplit_blockDiagonal full m J e (χ k) (fun _ => A k)

end Q484.Compression
