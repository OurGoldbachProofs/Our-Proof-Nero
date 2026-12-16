import Q484.Spectral.PolynomialRestriction

namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {s d r : ℕ} {C H : Type} [Fintype C] [Fintype H]

set_option maxHeartbeats 800000 in
theorem polynomialCost
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (j : Fin s) (U : Bool → Matrix H H GaussianInt[X])
    (P : Bool → Matrix (C × H) (Fin r) GaussianInt[X])
    (Q : Bool → Matrix (Fin r) (C × H) GaussianInt[X])
    (model : ∀ w, M w j.rev.val =
      polynomialStep (U (decide (w j.rev = 1))) (P (decide (w j.rev = 1)))
        (Q (decide (w j.rev = 1))))
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0)
    (σ : ((∀ i, transferInput s d C H i) → ℂ) → ℝ)
    (φ : FourTensor (correctionTarget C H) → ℝ)
    (mono : ∀ (X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ) T,
      σ (contractSites X (incidenceTensor (stepSite j) (correctionTarget C H) T)) ≤ φ T)
    (bound : ℝ)
    (step : ∀ A B : Matrix (C × H) (C × H) ℂ, A.rank ≤ r → B.rank ≤ r →
      φ (actualStep (fun b => (U b).map (gaussianEval f (l+m) z)) A B) ≤ bound) :
    σ (chainFactor (fun w i => (M w i).map (gaussianEval f (l+m) z)) R L (.inl j)) ≤ bound := by
  obtain ⟨A, B, ha, hb, X, hX⟩ := polynomialRestriction M R L j U P Q model f l m z hz
  rw [hX]
  exact (mono X _).trans (step A B ha hb)

end Q484.Spectral
