import Q484.Spectral.GaussianLaurent
import Q484.Spectral.WireStep

namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {C H : Type} {r : ℕ}

noncomputable def polynomialStep (U : Matrix H H GaussianInt[X])
    (P : Matrix (C × H) (Fin r) GaussianInt[X])
    (Q : Matrix (Fin r) (C × H) GaussianInt[X]) :
    Matrix (C × H) (C × H) GaussianInt[X] :=
  Matrix.of fun u v => (if u.1 = v.1 then U u.2 v.2 else 0) + (P * Q) u v

/-- The same two rectangular factors certify the rank at every nonzero node,
including evaluation under the conjugate coefficient embedding. -/
theorem polynomialStep_eval [Fintype C] [Fintype H]
    (U : Matrix H H GaussianInt[X])
    (P : Matrix (C × H) (Fin r) GaussianInt[X])
    (Q : Matrix (Fin r) (C × H) GaussianInt[X])
    (f : GaussianInt →+* ℂ) (d e : ℕ) (z : ℂ) (hz : z ≠ 0) :
    ∃ A : Matrix (C × H) (C × H) ℂ, A.rank ≤ r ∧
      ∀ u v, ((polynomialStep U P Q).map (gaussianEval f (d+e) z)) u v =
        wireEnd u.1 v.1 * U.map (gaussianEval f (d+e) z) u.2 v.2 + A u v := by
  refine ⟨(P * Q).map (gaussianEval f (d+e) z), ?_, ?_⟩
  · rw [gaussianMatrix_mul f d e z hz]
    exact (Matrix.rank_mul_le_left _ _).trans (by
      simpa using Matrix.rank_le_card_width (P.map (gaussianEval f d z)))
  · intro u v
    by_cases h : u.1 = v.1 <;>
      simp [polynomialStep, wireEnd, h, gaussianEval, mul_add]

end Q484.Spectral
