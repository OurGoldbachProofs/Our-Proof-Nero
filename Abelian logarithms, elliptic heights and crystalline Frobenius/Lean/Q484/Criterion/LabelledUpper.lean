import Q484.Spectral.AssignedFromSystems
import Q484.Spectral.RepeatedChainBound
import Q484.Spectral.StationFamily

namespace Q484.Criterion
open Real Q484.Spectral
open scoped Classical

variable {s d t r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]

set_option maxHeartbeats 2000000 in
theorem labelledUpper {Γ : Type*} {level : ℝ} (F : StationFamily s level Γ)
    (ω : planeImage F.chain d t)
    (cost : ℕ → ℝ) (base : ℝ)
    (budget : (t : ℝ) * (∑ i : Fin (s+1), cost i.val) ≤ base)
    (τ : Fin s → FourTensor (correctionTarget C H) → ℝ)
    (place : ∀ j (X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ) T,
      (F.lifted ω).value (transferInput s d C H) (contractSites X (incidenceTensor (stepSite j) (correctionTarget C H) T)) ≤ τ j T)
    (step : ∀ j (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ),
      A.rank ≤ r → B.rank ≤ r → τ j (actualStep U A B) ≤ exp (cost j.rev.val * log 2 / F.scale))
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
  let E := F.lifted ω
  have bound := repeatedChainBound U B R L bit rank
    ((imageSystem F.chain d t ω).value (siteBasis s d t)) (E.value (extendedBasis s d t))
    (F.extend ω) (E.value (fun i => Fin t × (Fin s ⊕ Bool) → transferInput s d C H i))
    (E.value (transferInput s d C H)) (E.mono _ _)
    (E.mult (Fin t × (Fin s ⊕ Bool)) (fun _ => transferInput s d C H))
    (E.nonneg _) (E.value (fun _ => Unit)) (E.mono _ _) (E.unit 1 one_ne_zero)
    τ place cost F.scale base 0 F.bounds.1 step (by simpa using budget)
    (last _ R L)
  simpa only [mul_zero, zero_div, sub_zero] using bound

end Q484.Criterion
