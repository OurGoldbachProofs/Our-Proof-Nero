import Q484.Compression.CorrectionBounds
import Q484.Smooth.ChainError

namespace Q484.Compression
open Q484.Smooth

variable {X Y : Type*} [Fintype X] {a b c B δ : ℝ}

theorem corrected_entryApprox (i : Matrix Y X ℂ) (A : Matrix X X ℂ)
    (p : Matrix X Y ℂ) (D U : Matrix Y Y ℂ)
    (hi : ∀ r s, ‖i r s‖ ≤ a) (ha : ∀ r s, ‖A r s‖ ≤ b)
    (hp : ∀ r s, ‖p r s‖ ≤ c)
    (herr : ∀ r s, ‖D r s - U r s‖ ≤ δ) (hd : 0 ≤ δ)
    (hB : (Fintype.card X : ℝ)^2 * a * b * c + δ ≤ B) (r s : Y) :
    entryApprox B δ ((U + (i * A * p - D)) r s) ((i * A * p) r s) := by
  refine ⟨(corrected_entry_of_error i A p D hi ha hp U herr r s).trans hB,
    (padded_entry_bound i A p hi ha hp r s).trans ((le_add_of_nonneg_right hd).trans hB), ?_⟩
  rw [Matrix.add_apply, Matrix.sub_apply, show U r s + ((i * A * p) r s - D r s) -
    (i * A * p) r s = U r s - D r s by abel, norm_sub_rev]
  exact herr r s

theorem corrected_entryApprox_diag [DecidableEq X] (i : Matrix Y X ℂ)
    (f : X → ℂ) (p : Matrix X Y ℂ) (D U : Matrix Y Y ℂ)
    (hi : ∀ r s, ‖i r s‖ ≤ a) (hf : ∀ x, ‖f x‖ ≤ b) (hb : 0 ≤ b)
    (hp : ∀ r s, ‖p r s‖ ≤ c)
    (herr : ∀ r s, ‖D r s - U r s‖ ≤ δ) (hd : 0 ≤ δ)
    (hB : (Fintype.card X : ℝ)^2 * a * b * c + δ ≤ B) (r s : Y) :
    entryApprox B δ ((U + (i * Matrix.diagonal f * p - D)) r s)
      ((i * Matrix.diagonal f * p) r s) := by
  refine corrected_entryApprox i _ p D U hi ?_ hp herr hd hB r s
  intro x y
  by_cases h : x = y
  · subst y
    simpa using hf x
  · simpa [Matrix.diagonal_apply, h] using hb

end Q484.Compression
