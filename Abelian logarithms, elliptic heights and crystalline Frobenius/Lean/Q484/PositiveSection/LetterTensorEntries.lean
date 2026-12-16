import Q484.PositiveSection.LetterTensorDen
import Q484.PositiveSection.LetterTensorMul

namespace Q484.PositiveSection
open Q484.Smooth Q484.Compression Q484.Corners

theorem letterTensorMulEntries (Λ T : Type) [Fintype Λ] [DecidableEq Λ]
    [Fintype T] [DecidableEq T] {R G : Type} [Fintype R] [DecidableEq R]
    [Fintype G] {d J : ℕ} {K S : Type*} [Field K] [CommRing S] [Algebra S K]
    (Z : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    {D : Ideal S} {size : ℝ}
    (hden : ∀ r i j, IdealClears D ((Z r * U) i j))
    (hall : ∀ r (σ : K →+* ℂ) i j, ‖σ ((Z r * U) i j)‖ ≤ size)
    (hsize : 0 ≤ size) :
    ∀ i j, IdealClears (D ^ Fintype.card R)
      ((globalBlocks (fun _ : Λ => globalShiftJointField T Z) *
        globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) i j) ∧
      ∀ σ : K →+* ℂ, ‖σ ((globalBlocks (fun _ : Λ => globalShiftJointField T Z) *
        globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) i j)‖ ≤
          size ^ Fintype.card R := by
  intro i j
  have hz : IdealClears (D ^ Fintype.card R) (0 : K) ∧
      ∀ σ : K →+* ℂ, ‖σ 0‖ ≤ size ^ Fintype.card R := by
    refine ⟨fun _ _ => ⟨0, by simp⟩, fun σ => ?_⟩
    rw [map_zero, norm_zero]
    exact pow_nonneg hsize _
  rw [← letterTensorMul Λ T Z U]
  simp only [globalBlocks, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
    globalShiftJointField_apply]
  split
  · split
    · refine ⟨letterTensorDen (fun r =>
        hden r (i.2.2 r, i.2.1.2 r) (j.2.2 r, j.2.1.2 r)), fun σ => ?_⟩
      rw [map_prod, norm_prod]
      refine le_trans (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun r _ => hall r σ (i.2.2 r, i.2.1.2 r) (j.2.2 r, j.2.1.2 r))) ?_
      simp
    · exact hz
  · exact hz

end Q484.PositiveSection
