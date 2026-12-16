import Q484.Spectral.GaugeFamily
import Q484.Spectral.ReindexGauge

namespace Q484.Spectral
open Matrix Polynomial
open scoped Classical

variable {s d t A r : ℕ} {I H : Type} [Fintype I] [Fintype H]
  [DecidableEq I] [DecidableEq H]

abbrev gaugeRepeatState (I H : Type) (A r s : ℕ) :=
  (Fin r × I) × (Fin (packingBound A r s) × H)

set_option maxHeartbeats 1000000 in
theorem gaugeFamily_nonzero (hr : 0 < r)
    (c : (Fin s → Fin 2) → ℕ → Fin A → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ)
    (R : Matrix (gaugeFamilyState I H A r s) (EndIndex s d) ℂ)
    (L : Matrix (EndIndex s d) (gaugeFamilyState I H A r s) ℂ)
    (z : ℂ) (hz : z ≠ 0) :
    ∃ (R' : Matrix (gaugeRepeatState I H A r s) (EndIndex s d) ℂ)
      (L' : Matrix (EndIndex s d) (gaugeRepeatState I H A r s) ℂ)
      (F : ℕ → Matrix (Fin A × (I × H)) (Fin A × (I × H)) ℂ →
        Matrix (gaugeRepeatState I H A r s) (gaugeRepeatState I H A r s) ℂ),
      (∀ w j, (F j (B w j)).rank = (B w j).rank) ∧
      chainOutput (t := t) (fun w j => (gaugeFamily hr c B w j).map (Polynomial.eval z)) R L =
        chainOutput (fun w j => Matrix.kronecker (1 : Matrix (Fin r × I) (Fin r × I) ℂ)
          (compressedGauge r s j z (c w j)) + F j (B w j)) R' L' := by
  let e := chainPacking (I × H) A r s hr
  let D := fun j => diagonal (packedWeight r (packingBound A r s) I H z j)
  let E := fun j => diagonal (fun u => (packedWeight r (packingBound A r s) I H z j u)⁻¹)
  let f := (repeatEquiv r (packingBound A r s) I H).symm
  refine ⟨(E 0 * R).submatrix f id, (L * D s).submatrix id f,
    fun j T => (E (j+1) * padMatrix (e (j+1)) (e j) T * D j).submatrix f f, ?_, ?_⟩
  · intro w j
    exact (packedGauge_reindex (s := s) hr z hz (c w) (B w) L R).2 j
  · funext y
    unfold chainOutput
    refine Finset.prod_congr rfl fun k _ => ?_
    let w := fun j => y (.inr j) k
    simp_rw [gaugeFamily_eval]
    exact congrArg (fun P : Matrix (EndIndex s d) (EndIndex s d) ℂ =>
      P (y (.inl 1) k) (y (.inl 0) k))
      (packedGauge_reindex (s := s) hr z hz (c w) (B w) L R).1

end Q484.Spectral

