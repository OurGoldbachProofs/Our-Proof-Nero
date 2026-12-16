import Q484.Spectral.SignedRepeatedBound
import Q484.Spectral.LaurentNodes

namespace Q484.Upper
open Q484.Spectral Real Polynomial Q484.Criterion Matrix
open scoped Classical

set_option maxHeartbeats 2200000
set_option maxRecDepth 4096

structure AssignedData {s d t : ℕ} (φ : SiteTensor s d t → ℝ)
    (a : ℝ) (cost : ℕ → ℝ) (p : ChainEntries s d t → GaussianInt[X]) where
  I : Type
  H : Type
  [finI : Fintype I]
  [finH : Fintype H]
  [decI : DecidableEq I]
  [decH : DecidableEq H]
  A : ℕ
  r : ℕ
  ρ : ℕ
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
  q : GaussianInt[X]
  c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H GaussianInt[X]
  P : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin ρ) GaussianInt[X]
  Q : (Fin s → Fin 2) → ℕ → Matrix (Fin ρ) (Fin A × (I × H)) GaussianInt[X]
  R : Matrix (Fin A × (I × H)) (EndIndex s d) GaussianInt[X]
  L : Matrix (EndIndex s d) (Fin A × (I × H)) GaussianInt[X]
  bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      c w i.val = c w' i.val ∧ P w i.val = P w' i.val ∧ Q w i.val = Q w' i.val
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
  eq : p = weightedChain q (fun w j => assignedPolynomial (c w j) (P w j) (Q w j)) L R

theorem AssignedData.bound {s d t : ℕ} {φ : SiteTensor s d t → ℝ}
    {a : ℝ} {cost : ℕ → ℝ} {p : ChainEntries s d t → GaussianInt[X]}
    (cert : AssignedData φ a cost p) (ha : 0 < a)
    (hb : 0 ≤ (t : ℝ) * (∑ i : Fin (s+1), cost i.val))
    (N : ℕ) (j : Fin (2*N+1)) (b : Bool) :
    φ (signedEvaluation p N (laurentNodes N j) b) ≤
      exp (((t : ℝ) * (∑ i : Fin (s+1), cost i.val)) * log 2 / a) := by
  obtain @⟨I,H,finI,finH,decI,decH,A,r,ρ,hr,hn,χ,ψ,mult,mono,add,nonneg,scalar,
    restrict,q,c,P,Q,R,L,bit,χe,trivial,ψe,σ,monoE,multE,hnE,unit,single,norm,
    τ,place,step,last,eq⟩ := cert
  rw [eq]
  exact signedRepeatedBound hr a _ ha hb φ hn χ ψ mult mono add nonneg scalar restrict
    q N 0 0 0 0 b _ (laurentNodes_ne_zero N j) c P Q R L bit χe trivial ψe σ
    monoE multE hnE unit single norm τ place cost step le_rfl last

end Q484.Upper

