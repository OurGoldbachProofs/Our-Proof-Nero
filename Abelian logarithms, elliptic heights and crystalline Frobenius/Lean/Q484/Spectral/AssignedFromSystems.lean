import Q484.Spectral.OrdinarySystem
import Q484.Upper.AssignedData

namespace Q484.Spectral
open Q484.Upper Real Polynomial Q484.Criterion Matrix
open scoped Classical

instance extendedBasisFinite (s d t : ℕ) (i : ExtendedSites s) : Fintype (extendedBasis s d t i) := by
  cases i <;> unfold extendedBasis <;> infer_instance

set_option maxHeartbeats 2000000 in
noncomputable def assignedFromSystems {s d t A r ρ : ℕ}
    {I H : Type} [Fintype I] [Fintype H] [DecidableEq I] [DecidableEq H]
    (G : OrdinarySystem (ChainSites s)) (E : OrdinarySystem (ExtendedSites s))
    (a : ℝ) (cost : ℕ → ℝ) (hr : 0 < r)
    (extend : ∀ V, E.value (extendedBasis s d t) (extendTensor V) =
      G.value (siteBasis s d t) V)
    (q : GaussianInt[X])
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H GaussianInt[X])
    (P : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      c w i.val = c w' i.val ∧ P w i.val = P w' i.val ∧ Q w i.val = Q w' i.val)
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
    : AssignedData (G.value (siteBasis s d t)) a cost
      (weightedChain q (fun w j => assignedPolynomial (c w j) (P w j) (Q w j)) L R) where
  I := I
  H := H
  A := A
  r := r
  ρ := ρ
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
  q := q
  c := c
  P := P
  Q := Q
  R := R
  L := L
  bit := bit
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
  eq := rfl

end Q484.Spectral
