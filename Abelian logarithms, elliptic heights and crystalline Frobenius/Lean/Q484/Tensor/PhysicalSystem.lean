import Q484.Spectral.AssignedFromSystems
import Q484.Tensor.AssignedChain

namespace Q484.Tensor
open Q484.Upper Q484.Spectral Real Polynomial Q484.Criterion Matrix
open scoped Classical

variable {s d t A ρ : ℕ}
  {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]

/-- The spectral estimates do not depend on the coefficients or the rounding. -/
structure PhysicalSystem (s d t A ρ : ℕ) (I H : Type)
    [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    (G : OrdinarySystem (ChainSites s)) (a : ℝ) (cost : ℕ → ℝ) where
  E : OrdinarySystem (ExtendedSites s)
  r : ℕ
  hr : 0 < r
  extend : ∀ V, E.value (extendedBasis s d t) (extendTensor V) = G.value (siteBasis s d t) V
  τ : Fin s → FourTensor (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) → ℝ
  place : ∀ j (X : ∀ i, Matrix (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i)
        (incidenceBasis (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) i) ℂ) T,
      E.value (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H)) (contractSites X (incidenceTensor (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) T)) ≤ τ j T
  step : ∀ j (U : Bool → Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ) (D B : Matrix ((Fin r × I) × (Fin (packingBound A r s) × H)) ((Fin r × I) × (Fin (packingBound A r s) × H)) ℂ),
      D.rank ≤ ρ → B.rank ≤ ρ → τ j (actualStep U D B) ≤ exp (cost j.rev.val * log 2 / a)
  last : ∀ (M : (Fin s → Fin 2) → ℕ →
        Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      E.value (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H)) (chainFactor M R' L' (.inr true)) ≤ exp (cost s * log 2 / a)

set_option maxHeartbeats 2400000 in
noncomputable def PhysicalSystem.assign
    {G : OrdinarySystem (ChainSites s)} {a : ℝ} {cost : ℕ → ℝ}
    (h : PhysicalSystem s d t A ρ I H G a cost)
    (c : Fin s → Fin 2 → Fin A → Matrix H H GaussianInt[X])
    (P : Fin s → Fin 2 → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : Fin s → Fin 2 → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (q : GaussianInt[X])
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X]) :
    AssignedData (G.value (siteBasis s d t)) a cost (assignedChain c P Q q L R) :=
  assignedFromSystems G h.E a cost h.hr h.extend q (stationAtBit c) (stationAtBit P)
    (stationAtBit Q) R L (assignedStation_bit c P Q) h.τ h.place h.step h.last

end Q484.Tensor
