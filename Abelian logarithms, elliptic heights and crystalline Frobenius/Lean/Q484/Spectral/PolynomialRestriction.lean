import Q484.Spectral.PolynomialStep
import Q484.Spectral.StepRestriction

namespace Q484.Spectral
open Polynomial
open scoped Classical

variable {s d r : ℕ} {C H : Type} [Fintype C] [Fintype H]

set_option maxHeartbeats 1000000 in
theorem polynomialRestriction
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (j : Fin s) (U : Bool → Matrix H H GaussianInt[X])
    (P : Bool → Matrix (C × H) (Fin r) GaussianInt[X])
    (Q : Bool → Matrix (Fin r) (C × H) GaussianInt[X])
    (model : ∀ w, M w j.rev.val =
      polynomialStep (U (decide (w j.rev = 1))) (P (decide (w j.rev = 1)))
        (Q (decide (w j.rev = 1))))
    (f : GaussianInt →+* ℂ) (l m : ℕ) (z : ℂ) (hz : z ≠ 0) :
    ∃ A B : Matrix (C × H) (C × H) ℂ, A.rank ≤ r ∧ B.rank ≤ r ∧
    ∃ X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ,
      chainFactor (fun w i => (M w i).map (gaussianEval f (l+m) z)) R L (.inl j) =
        contractSites X (incidenceTensor (stepSite j) (correctionTarget C H)
          (actualStep (fun b => (U b).map (gaussianEval f (l+m) z)) A B)) := by
  obtain ⟨A, ha, ea⟩ := polynomialStep_eval (U true) (P true) (Q true) f l m z hz
  obtain ⟨B, hb, eb⟩ := polynomialStep_eval (U false) (P false) (Q false) f l m z hz
  refine ⟨A, B, ha, hb, stepRestriction _ R L j _ A B ?_⟩
  intro w u v
  erw [model w]
  cases decide (w j.rev = 1)
  · exact eb u v
  · exact ea u v

end Q484.Spectral

