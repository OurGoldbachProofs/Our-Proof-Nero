import Q484.Spectral.PolynomialStep
import Q484.Spectral.SampleMass

namespace Q484.Spectral
open Polynomial
open scoped Classical

theorem gaussianMass_add (p q : GaussianInt[X]) :
    gaussianMass (p + q) ≤ gaussianMass p + gaussianMass q := by
  simpa [Fintype.sum_bool, add_comm] using gaussianMass_sum Finset.univ (fun b : Bool => if b then p else q)

variable {C H : Type} {r s d t : ℕ}

theorem polynomialStep_mass (U : Matrix H H GaussianInt[X])
    (P : Matrix (C × H) (Fin r) GaussianInt[X])
    (Q : Matrix (Fin r) (C × H) GaussianInt[X])
    (a b c : ℝ) (ha : 0 ≤ a) (hu : ∀ i j, gaussianMass (U i j) ≤ a)
    (hp : ∀ i j, gaussianMass (P i j) ≤ b) (hq : ∀ i j, gaussianMass (Q i j) ≤ c)
    (u v : C × H) :
    gaussianMass (polynomialStep U P Q u v) ≤ a + r * (b * c) := by
  unfold polynomialStep
  rw [Matrix.of_apply]
  refine (gaussianMass_add _ _).trans (add_le_add ?_ ?_)
  · split
    · exact hu _ _
    · simpa [gaussianMass] using ha
  · simpa only [Fintype.card_fin] using gaussianMass_matrix P Q b c hp hq u v

variable [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

theorem polynomialStep_weighted_mass (q : GaussianInt[X])
    (U : (Fin s → Fin 2) → ℕ → Matrix H H GaussianInt[X])
    (P : (Fin s → Fin 2) → ℕ → Matrix (C × H) (Fin r) GaussianInt[X])
    (Q : (Fin s → Fin 2) → ℕ → Matrix (Fin r) (C × H) GaussianInt[X])
    (L : Matrix (EndIndex s d) (C × H) GaussianInt[X])
    (R : Matrix (C × H) (EndIndex s d) GaussianInt[X])
    (B : ℝ) (hb : 0 ≤ B)
    (hu : ∀ w i, i < s → ∀ j k, gaussianMass (U w i j k) ≤ B)
    (hp : ∀ w i, i < s → ∀ j k, gaussianMass (P w i j k) ≤ B)
    (hq : ∀ w i, i < s → ∀ j k, gaussianMass (Q w i j k) ≤ B)
    (hl : ∀ j k, gaussianMass (L j k) ≤ B) (hr : ∀ j k, gaussianMass (R j k) ≤ B)
    (y : ChainEntries s d t) :
    gaussianMass (weightedChain q (fun w i => polynomialStep (U w i) (P w i) (Q w i))
      L R y) ≤ gaussianMass q *
      (((Fintype.card (C × H) : ℝ) * (B + r * (B * B))) ^ (s + 2)) ^ t := by
  have hB : B ≤ B + r * (B * B) := le_add_of_nonneg_right (by positivity)
  exact weightedChain_mass q (fun w i => polynomialStep (U w i) (P w i) (Q w i)) L R _ (hb.trans hB)
    (fun w i hi => polynomialStep_mass (U w i) (P w i) (Q w i) B B B hb
      (hu w i hi) (hp w i hi) (hq w i hi))
    (fun j k => (hl j k).trans hB) (fun j k => (hr j k).trans hB) y

end Q484.Spectral
