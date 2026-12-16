import Q484.Compression.CorrectedApprox

namespace Q484.Smooth

open Q484.Compression

/-- Lines 529–534. Charge rounding the correction separately from
    approximating the main word, then apply the exact correction lemma. -/
theorem corrected_entryApprox_diag_round {X Y : Type*} [Fintype X] [DecidableEq X]
    {a b c B δ ε : ℝ} (i : Matrix Y X ℂ) (f : X → ℂ) (p : Matrix X Y ℂ)
    (D U C : Matrix Y Y ℂ)
    (hi : ∀ r s, ‖i r s‖ ≤ a) (hf : ∀ x, ‖f x‖ ≤ b) (hb : 0 ≤ b)
    (hp : ∀ r s, ‖p r s‖ ≤ c)
    (herr : ∀ r s, ‖D r s - U r s‖ ≤ δ) (hd : 0 ≤ δ)
    (hcorr : ∀ r s, ‖C r s - (i * Matrix.diagonal f * p - D) r s‖ ≤ ε)
    (he : 0 ≤ ε)
    (hB : (Fintype.card X : ℝ)^2 * a * b * c + (δ + ε) ≤ B) (r s : Y) :
    entryApprox B (δ + ε) ((U + C) r s) ((i * Matrix.diagonal f * p) r s) := by
  let E := i * Matrix.diagonal f * p - D
  have h : ∀ j k, ‖D j k - (U + (C - E)) j k‖ ≤ δ + ε := by
    intro j k
    rw [Matrix.add_apply, Matrix.sub_apply, ← sub_sub]
    exact (norm_sub_le _ _).trans (add_le_add (herr j k) (hcorr j k))
  have result := corrected_entryApprox_diag i f p D (U + (C - E)) hi hf hb hp h
    (add_nonneg hd he) hB r s
  change entryApprox B (δ + ε) ((U + (C - E) + E) r s)
    ((i * Matrix.diagonal f * p) r s) at result
  rwa [add_assoc, sub_add_cancel] at result

end Q484.Smooth
