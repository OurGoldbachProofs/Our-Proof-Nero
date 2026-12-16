import Q484.Spectral.ActualStep

namespace Q484.Spectral
open Real

/-- A restriction to a smaller set of sites changes the exponent used to
recover the additive logarithmic value from the ordinary spectrum. -/
theorem rescaleSpectrum {a b x c : ℝ} (ha : 0 < a) (hb : 0 < b)
    (hx : 0 ≤ x) (h : x ≤ exp (c * log 2 / b)) :
    x ^ (b / a) ≤ exp (c * log 2 / a) := by
  refine (Real.rpow_le_rpow hx h (div_nonneg hb.le ha.le)).trans_eq ?_
  rw [← Real.exp_mul]
  congr 1
  field_simp

variable {C H : Type} [Fintype C] [Fintype H]

theorem rescaleStep {s r : ℕ} (a : ℝ) (b : Fin s → ℝ)
    (φ : Fin s → FourTensor (correctionTarget C H) → ℝ)
    (cost : ℕ → ℝ) (ha : 0 < a) (hb : ∀ i, 0 < b i)
    (hn : ∀ i T, 0 ≤ φ i T)
    (bound : ∀ j (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r → φ j (actualStep U A B) ≤
        exp (cost j.rev.val * log 2 / b j)) :
    ∀ j (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r → (φ j (actualStep U A B)) ^ (b j / a) ≤
        exp (cost j.rev.val * log 2 / a) := by
  intro j U A B hA hB
  exact rescaleSpectrum ha (hb j) (hn j _) (bound j U A B hA hB)

end Q484.Spectral

