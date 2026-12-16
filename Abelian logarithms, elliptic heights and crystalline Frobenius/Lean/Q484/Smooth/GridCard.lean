import Q484.Smooth.GridSlice
import Q484.Smooth.SliceEmbedding

namespace Q484.Smooth

variable {I : Type*} [Fintype I] {H m N : ℕ}

theorem gridCard (L : Matrix I (testGrid H m N) ℂ)
    (R : Matrix (testGrid H m N) I ℂ) (h : R * L = 1) :
    Fintype.card (testGrid H m N) ≤ Fintype.card I := by
  have hr := (Matrix.rank_mul_le_left R L).trans R.rank_le_card_width
  rw [h] at hr
  simpa using hr

theorem gridSliceBudget (s : ℕ) (L : Matrix I (testGrid H m N) ℂ)
    (R : Matrix (testGrid H m N) I ℂ) (h : R * L = 1)
    {U : ℕ} (hi : Fintype.card I ≤ 2^(U/2)) :
    2^(m*s) * Fintype.card (sliceData H m N s) ≤ 2^(U/2) := by
  have he := (Fintype.card_le_of_embedding (gridEmbed N s m H)).trans
    ((gridCard L R h).trans hi)
  have hw : Fintype.card (sliceWords m s) = 2^(m*s) := by
    simp [sliceWords, Fintype.card_fun]
  unfold sliceEndpoint at he
  rw [Fintype.card_prod, hw, Nat.mul_comm] at he
  exact he

end Q484.Smooth
