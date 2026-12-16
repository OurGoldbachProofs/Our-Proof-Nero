import Q484.MovingCompare.RoundWave
import Q484.Upper.AssignedData

namespace Q484.MovingCompare
open Q484.Upper Q484.Spectral Real Polynomial Q484.Criterion Matrix
open scoped Classical

set_option maxHeartbeats 3200000
set_option maxRecDepth 8192

structure AssignedSystem {s d t : ℕ} (φ : SiteTensor s d t → ℝ)
    (a : ℝ) (cost : ℕ → ℝ) (I H : Type) [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] (A ρ : ℕ) where
  r : ℕ
  hr : 0 < r
  hn : ∀ T, 0 ≤ φ T
  χ : ∀ n : ℕ, ((∀ i, Fin n → siteBasis s d t i) → ℂ) → ℝ
  ψ : ∀ n : ℕ, ((∀ i, Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) → ℂ) → ℝ
  mult : ∀ n T, χ n (sitePower n T) = (φ T) ^ n
  mono : ∀ n (A : ∀ i, Matrix (Fin n → siteBasis s d t i)
      (Fin (n * (t*s*((r-1)^2)) + 1) × (Fin n → siteBasis s d t i)) ℂ) V, χ n (contractSites A V) ≤ ψ n V
  add : ∀ n U, ψ n (blockTensor U) = ∑ j, χ n (U j)
  nonneg : ∀ n T, 0 ≤ χ n T
  scalar : ∀ n (c : ℂ) T, χ n (c • T) ≤ χ n T
  restrict : ∀ (A : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V, φ (contractSites A V) ≤ φ V
  χe : ExtendedTensor s d t → ℝ
  trivial : ∀ V, χe (extendTensor V) = φ V
  ψe : ((∀ i, Fin t × (Fin s ⊕ Bool) → transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) → ℂ) → ℝ
  σ : ((∀ i, transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) → ℂ) → ℝ
  monoE : ∀ (P : ∀ i, Matrix (extendedBasis s d t i)
      (Fin t × (Fin s ⊕ Bool) → transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) ℂ) V,
      χe (contractSites P V) ≤ ψe V
  multE : ∀ V : Fin t × (Fin s ⊕ Bool) → ((∀ i, transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) → ℂ),
      ψe (siteProduct (d := fun _ => transferInput s d (Fin r × I) (Fin (packingBound A r s) × H)) V) = ∏ j, σ (V j)
  hnE : ∀ V, 0 ≤ σ V
  unit : ((ExtendedSites s → Unit) → ℂ) → ℝ
  single : ∀ (A : ∀ i, Matrix (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i) Unit ℂ) V,
      σ (contractSites A V) ≤ unit V
  norm : unit (fun _ => 1) = 1
  τ : Fin s → FourTensor (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) → ℝ
  place : ∀ j (X : ∀ i, Matrix (transferInput s d (Fin r × I) (Fin (packingBound A r s) × H) i)
        (incidenceBasis (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) i) ℂ) T,
      σ (contractSites X (incidenceTensor (stepSite j) (correctionTarget (Fin r × I) (Fin (packingBound A r s) × H)) T)) ≤ τ j T
  step : ∀ j (U : Bool → Matrix (Fin (packingBound A r s) × H) (Fin (packingBound A r s) × H) ℂ) (D B : Matrix ((Fin r × I) × (Fin (packingBound A r s) × H)) ((Fin r × I) × (Fin (packingBound A r s) × H)) ℂ),
      D.rank ≤ ρ → B.rank ≤ ρ → τ j (actualStep U D B) ≤ exp (cost j.rev.val * log 2 / a)
  last : ∀ (M : (Fin s → Fin 2) → ℕ →
        Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ)
      (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ),
      σ (chainFactor M R' L' (.inr true)) ≤ exp (cost s * log 2 / a)

variable {s d t A ρ : ℕ} {I H S J K : Type} [Fintype I] [Fintype H]
    [DecidableEq I] [DecidableEq H] [Fintype J]
    {φ : SiteTensor s d t → ℝ} {a : ℝ} {cost : ℕ → ℝ}

theorem AssignedSystem.data (sys : AssignedSystem φ a cost I H A ρ)
    (m : ℕ) (label : J → (Fin s → Fin 2) → ℕ → S)
    (bit : ∀ i (j : Fin s) (w w' : Fin s → Fin 2), w j = w' j →
      label i w j.val = label i w' j.val)
    (c : S → Fin A → Matrix H H GaussianInt[X])
    (P : S → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X])
    (Q : S → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X])
    (B : J → Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X])
    (Y : J → Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X])
    (q : K → J → GaussianInt[X])
    (dq : ∀ ξ i, (q ξ i).natDegree ≤ 2*m)
    (dU : ∀ z, entryDegreeLE (assignedPolynomial (c z) (P z) (Q z)) (2*(m+m)))
    (dB : ∀ i, entryDegreeLE (B i) (2*m)) (dY : ∀ i, entryDegreeLE (Y i) (2*m))
    (ξ : K) (i : J) :
    Nonempty (AssignedData φ a cost
      ((roundWave t m label (fun z => assignedPolynomial (c z) (P z) (Q z))
        B Y q dq dU dB dY).poly ξ i)) := by
  refine ⟨⟨I,H,A,sys.r,ρ,sys.hr,sys.hn,sys.χ,sys.ψ,sys.mult,sys.mono,sys.add,
    sys.nonneg,sys.scalar,sys.restrict,q ξ i,(fun w j => c (label i w j)),
    (fun w j => P (label i w j)),(fun w j => Q (label i w j)),Y i,B i,?_,
    sys.χe,sys.trivial,sys.ψe,sys.σ,sys.monoE,sys.multE,sys.hnE,sys.unit,sys.single,
    sys.norm,sys.τ,sys.place,sys.step,sys.last,rfl⟩⟩
  intro j w w' h
  exact ⟨congrArg c (bit i j w w' h), congrArg P (bit i j w w' h), congrArg Q (bit i j w w' h)⟩

end Q484.MovingCompare
