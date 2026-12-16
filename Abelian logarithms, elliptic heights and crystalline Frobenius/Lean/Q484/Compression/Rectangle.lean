import Q484.Compression.ActionMatrix
import Q484.Compression.FourierMatrix
import Q484.Compression.Inverse
import Q484.Compression.Transport

namespace Q484.Compression

variable {T G I : Type*} [AddCommGroup T] [AddCommGroup G]
  [Fintype T] [Fintype G] [Fintype I]
  [DecidableEq T] [DecidableEq G] [DecidableEq I]
  [DecidableEq (AddChar T ℂ)] [DecidableEq (AddChar G ℂ)] {m : ℕ}

set_option maxHeartbeats 800000 in
/-- One pair of maps works simultaneously for all scalar shifts and all
sets of discarded columns. Only the labels on retained pairs are required. -/
theorem compress_rectangle (nodes : AddChar T ℂ → Fin m → ℂ)
    (sep : ∀ φ, Function.Injective (nodes φ))
    (e : (AddChar T ℂ × Fin m) ↪ (I × G)) :
    ∃ i : Matrix (I × AddChar G ℂ) (T × Fin m) ℂ,
    ∃ p : Matrix (T × Fin m) (I × AddChar G ℂ) ℂ,
    p * i = 1 ∧
    ∀ (a : G) (χ : AddChar T ℂ) (c δ : ℂ) (bad : Finset (I × G)),
      (∀ j ∉ bad, ∃ x z, e x = j ∧ e z = blockTranslation a j ∧
        (∀ t, z.1 t = x.1 t * χ t) ∧ nodes z.1 z.2 = nodes x.1 x.2 + δ) →
      (i * truncatedProductMatrix (m := m)
        (fun t k => c * χ t * δ ^ k.val / (k.val.factorial : ℂ)) * p -
        Matrix.diagonal (fun q : I × AddChar G ℂ => c * q.2 (-a))).rank ≤ bad.card := by
  obtain ⟨V, hV, hU⟩ := exists_inverse_of_mulVec_bijective _
    (rectangleColumns_bijective sep)
  refine ⟨blockFourierMatrix I G * (inclusion e * V),
    rectangleColumns nodes * (inclusion e).transpose * blockFourierInverse I G,
    mode_retraction e _ _ hU _ _ (blockFourierInverse_mul_matrix I G), ?_⟩
  intro a χ c δ bad good
  rw [← blockFourierMatrix_conjugate I G a c]
  apply mode_rank e _ _ hV _ _ _ (blockTranslation a) c bad
  intro j hj
  obtain ⟨x,z,hx,hz,hχ,hδ⟩ := good j hj
  exact ⟨x,z,hx,hz,truncatedProductMatrix_rectangleColumns nodes x z χ c δ hχ hδ⟩

end Q484.Compression
