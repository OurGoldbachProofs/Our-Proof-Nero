import Q484.Upper.GridIndex
import Q484.Smooth.SliceSize
import Q484.Spectral.OperatorPower

namespace Q484.Upper
open Q484.Smooth Q484.Spectral

variable {K X : Type} [Field K] [Fintype X] [DecidableEq X]
    {N s m H d : ℕ}

theorem grid_size (w : (Fin (m*s) → Fin 2) ≃ sliceWords m s)
    (e : Fin d ≃ sliceData H m N s)
    (A : Fin (m*s) × Bool → Matrix X X K)
    (out : Matrix (sliceEndpoint H m N s) X K)
    (input : Matrix X (sliceEndpoint H m N s) K) (σ : K →+* ℂ)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hs : ∀ t i j, ‖σ (A t i j)‖ ≤ b)
    (ho : ∀ i j, ‖σ (out i j)‖ ≤ a) (hi : ∀ i j, ‖σ (input i j)‖ ≤ a) :
    arrayNorm (fun j => σ (sliceK A word out input (gridIndex w e j))) ≤
      Real.sqrt (Fintype.card (Entry (m*s) d)) *
        ((Fintype.card X : ℝ)^(m*s+1) * a^2 * b^(m*s)) := by
  rw [← sub_zero (fun j => σ (sliceK A word out input (gridIndex w e j)))]
  refine arrayNorm_of_uniform_error _ _ _ (by positivity) ?_
  intro j
  simpa [word] using sliceK_size A word out input σ ha hb hs ho hi (gridIndex w e j)

theorem grid_identity_size (A : Entry s d → ℂ) {δ : ℝ}
    (h : arrayNorm (A - identityEntry s d) ≤ δ * arrayNorm (identityEntry s d)) :
    arrayNorm A ≤ (1 + δ) * arrayNorm (identityEntry s d) := by
  have hb := arrayNorm_add_le (identityEntry s d) (A - identityEntry s d)
  rw [show identityEntry s d + (A - identityEntry s d) = A by abel] at hb
  rw [add_mul, one_mul]
  exact hb.trans (add_le_add le_rfl h)

end Q484.Upper
