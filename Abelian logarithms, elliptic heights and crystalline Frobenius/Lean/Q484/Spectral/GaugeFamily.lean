import Q484.Spectral.ComplexChain
import Q484.Spectral.GaugeDegree

namespace Q484.Spectral
open Matrix Polynomial
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

abbrev gaugeFamilyState (I H : Type) (A r s : ℕ) :=
  (Fin r × Fin (packingBound A r s)) × (I × H)

variable (hr : 0 < r)
  (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H ℂ)
  (B : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ)

noncomputable def gaugeFamily (hr : 0 < r)
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ)
    (w : Fin s → Fin 2) (j : ℕ) : Matrix (gaugeFamilyState I H A r s) (gaugeFamilyState I H A r s) ℂ[X] :=
  let e := chainPacking (I × H) A r s hr
  blockGauge r s j (repeatedInput I (c w j)) +
    (padMatrix (e (j+1)) (e j) (B w j)).map Polynomial.C

theorem gaugeFamily_degree (w : Fin s → Fin 2) (j : ℕ) :
    entryDegreeLE (gaugeFamily hr c B w j) ((r-1)^2) :=
  correctedBlock_degree_sharp r s j (repeatedInput I (c w j))
    (padMatrix (chainPacking (I × H) A r s hr (j+1))
      (chainPacking (I × H) A r s hr j) (B w j))

theorem gaugeFamily_eval (w : Fin s → Fin 2) (j : ℕ) (z : ℂ) :
    let e := chainPacking (I × H) A r s hr
    (gaugeFamily hr c B w j).map (Polynomial.eval z) =
      (blockGauge r s j (repeatedInput I (c w j))).map (Polynomial.eval z) +
      padMatrix (e (j+1)) (e j) (B w j) := by
  intro e
  ext u v
  simp [gaugeFamily, e]

set_option maxHeartbeats 800000 in
theorem gaugeFamily_zero
    (R : Matrix (Fin A × (I × H)) (EndIndex s d) ℂ)
    (L : Matrix (EndIndex s d) (Fin A × (I × H)) ℂ) :
    let e := chainPacking (I × H) A r s hr
    chainOutput (t := t) (fun w j => (gaugeFamily hr c B w j).map (Polynomial.eval 0))
      (paddingMatrix ℂ (e 0) * R) (L * (paddingMatrix ℂ (e s))ᵀ) =
      chainOutput (fun w j => assignedBlocks (repeatedInput I (c w j)) + B w j) R L := by
  intro e
  funext y
  unfold chainOutput
  refine Finset.prod_congr rfl fun k _ => ?_
  let w := fun j => y (.inr j) k
  simp_rw [gaugeFamily_eval]
  exact congrArg (fun P : Matrix (EndIndex s d) (EndIndex s d) ℂ =>
    P (y (.inl 1) k) (y (.inl 0) k))
      (packedChain_zero (s := s) hr (fun j => repeatedInput I (c w j)) (B w) L R)

end Q484.Spectral

