import Q484.MovingCompare.RoundAssignData
import Q484.Spectral.AssignedFromSystems
namespace Q484.MovingCompare
open Q484.Spectral Q484.Upper Real Polynomial Q484.Criterion Matrix
open scoped Classical

set_option maxHeartbeats 2000000 in
noncomputable def ordinaryAssigned {s d t A r ρ : ℕ}
    {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    (G : OrdinarySystem (ChainSites s)) (E : OrdinarySystem (ExtendedSites s))
    (a : ℝ) (cost : ℕ → ℝ) (hr : 0 < r)
    (extend : ∀ V, E.value (extendedBasis s d t) (extendTensor V) =
      G.value (siteBasis s d t) V)
    (τ : Fin s → FourTensor (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) → ℝ)
    (place : ∀ j (X : ∀ i, Matrix (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i)
        (incidenceBasis (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) i) ℂ) T,
      E.value (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H)) (contractSites X (incidenceTensor (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) T)) ≤ τ j T)
    (step : ∀ j (U : Bool → Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ) (D B : Matrix ((Fin r × I) × (Fin (packingBound A r s) × H)) ((Fin r × I) × (Fin (packingBound A r s) × H)) ℂ),
      D.rank ≤ ρ → B.rank ≤ ρ → τ j (actualStep U D B) ≤ exp (cost j.rev.val * log 2 / a))
    (last : ∀ (M : (Fin s → Fin 2) → ℕ →
        Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      E.value (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H)) (chainFactor M R' L' (.inr true)) ≤ exp (cost s * log 2 / a))
    : AssignedSystem (G.value (siteBasis s d t)) a cost I H A ρ where
  r := r
  hr := hr
  hn := G.nonneg _
  χ := fun n => G.value (fun i => Fin n → siteBasis s d t i)
  ψ := fun n => G.value (fun i => Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i))
  mult := G.power _
  mono := fun _ => G.mono _ _
  add := fun _ => G.add _ _
  nonneg := fun _ => G.nonneg _
  scalar := fun _ => G.scalar _
  restrict := G.mono _ _
  χe := E.value (extendedBasis s d t)
  trivial := extend
  ψe := E.value (fun i => Fin t × (Fin s ⊕ Bool) →
    transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i)
  σ := E.value (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H))
  monoE := E.mono _ _
  multE := E.mult (Fin t × (Fin s ⊕ Bool))
    (fun _ => transferInput s d (Fin r × I) (Fin (packingBound A r s) × H))
  hnE := E.nonneg _
  unit := E.value (fun _ => Unit)
  single := E.mono _ _
  norm := E.unit 1 one_ne_zero
  τ := τ
  place := place
  step := step
  last := last
end Q484.MovingCompare
