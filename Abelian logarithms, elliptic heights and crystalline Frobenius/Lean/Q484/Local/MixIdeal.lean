import Q484.PositiveSection.LetterTensorEntries
import Q484.PositiveSection.LetterTensorOne
import Q484.PositiveSection.LetterMixDen

namespace Q484.Local
open Q484.Smooth Q484.Compression Q484.Corners Q484.PositiveSection
open scoped NumberField

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2600000 in
theorem mixIdeal (Λ T : Type) [Fintype Λ] [DecidableEq Λ] [Fintype T] [DecidableEq T]
    {R G K S F : Type} [Fintype R] [DecidableEq R] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K] {d J : ℕ}
    (Z : S → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (U : Matrix (JetIndex d J × G) (JetIndex d J × G) K)
    (A : F → Matrix (Λ × ((T × (R → G)) × (R → JetIndex d J)))
      (Λ × ((T × (R → G)) × (R → JetIndex d J))) K)
    (D' I : Ideal (𝓞 K))
    (hcase : ∀ f, (∃ pick : R → S,
      A f = globalBlocks (fun _ : Λ => globalShiftJointField T (fun b => Z (pick b)))) ∨
      (∀ i j, IdealClears D' (A f i j)))
    (hden : ∀ t : Option S, ∀ i j, IdealClears I ((Option.elim t 1 Z * U) i j))
    (f : F) :
    ∀ i j, IdealClears (D' * I ^ Fintype.card R) ((A f *
      globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) i j) := by
  have tensor (Y : R → Matrix (JetIndex d J × G) (JetIndex d J × G) K)
      (hY : ∀ r i j, IdealClears I ((Y r * U) i j)) :
      ∀ i j, IdealClears (I ^ Fintype.card R)
        ((globalBlocks (fun _ : Λ => globalShiftJointField T Y) *
        globalBlocks (fun _ : Λ => globalShiftJointField T (fun _ : R => U))) i j) := by
    intro i j
    have hz : IdealClears (I ^ Fintype.card R) (0 : K) := fun _ _ => ⟨0, by simp⟩
    rw [← letterTensorMul Λ T Y U]
    simp only [globalBlocks, Matrix.submatrix_apply, Matrix.blockDiagonal_apply,
      globalShiftJointField_apply]
    split
    · split
      · exact letterTensorDen (fun r => hY r (i.2.2 r, i.2.1.2 r) (j.2.2 r, j.2.1.2 r))
      · exact hz
    · exact hz
  rcases hcase f with ⟨pick, hpick⟩ | hmask
  · rw [hpick]
    exact letterMixDenRight D' (tensor (fun r => Z (pick r)) (fun r => hden (some (pick r))))
  · have hc := tensor (fun _ => 1) (fun _ => hden none)
    rw [letterTensorOne, one_mul] at hc
    exact letterMixDen hmask hc

end Q484.Local
