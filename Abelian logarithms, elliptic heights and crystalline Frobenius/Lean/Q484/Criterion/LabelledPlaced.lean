import Q484.Criterion.LabelledUpper
import Q484.Spectral.PlacedInstance
import Q484.Spectral.RepeatedChainBound
import Q484.Spectral.StationFamily

namespace Q484.Criterion
open Real Q484.Spectral
open scoped Classical

variable {s d t r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 650000 in
theorem labelledPlaced {Γ : Type*} {level : ℝ} (F : StationFamily s level Γ)
    (ω : planeImage F.chain d t)
    (cost : ℕ → ℝ) (base : ℝ)
    (budget : (t : ℝ) * (∑ i : Fin (s+1), cost i.val) ≤ base)
    (step : ∀ (j : Fin s) (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r → (F.lifted ω).placed (stepSite j) (correctionTarget C H) (actualStep U A B) ≤ exp (cost j.rev.val * log 2 / F.scale))
    (last : ∀ (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
      (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ),
      (F.lifted ω).value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
        exp (cost s * log 2 / F.scale))
    (U : (Fin s → Fin 2) → ℕ → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      U w i.val = U w' i.val ∧ B w i.val = B w' i.val)
    (rank : ∀ w (i : Fin s), (B w i.val).rank ≤ r) :
    (imageSystem F.chain d t ω).value (siteBasis s d t)
      (chainOutput (fun w i => Matrix.kronecker (1 : Matrix C C ℂ) (U w i) + B w i) R L) ≤
        exp (base * log 2 / F.scale) := by
  exact labelledUpper (C := C) (H := H) (r := r) F ω cost base budget
    (fun j => (F.lifted ω).placed (stepSite j) (correctionTarget C H))
    (fun j => (F.lifted ω).placeExplicit (stepSite j) (correctionTarget C H) (transferInput s d C H))
    step last
    U B R L bit rank

end Q484.Criterion
