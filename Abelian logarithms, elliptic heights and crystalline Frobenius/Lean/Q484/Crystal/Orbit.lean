import Q484.Crystal.Generic
import Q484.Crystal.KatzOrbit

namespace Q484.Crystal

open MvPolynomial

variable {ι F K : Type*} [Field F] [Field K] [Algebra F K]

private lemma unmarkedEval (m : ι → K) (B : Matrix (Fin 2) (Fin 2) K)
    (p : MvPolynomial (Fin 2 × Fin 2) F) :
    aeval (markedEntries m B)
      (aeval (fun ij => (X (Sum.inr ij) : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) F)) p) =
      aeval (fun ij => B ij.1 ij.2) p := by
  suffices he : (aeval (markedEntries m B)).comp
      (aeval (fun ij => (X (Sum.inr ij) : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) F))) =
      (aeval (fun ij => B ij.1 ij.2) : MvPolynomial (Fin 2 × Fin 2) F →ₐ[F] K)
      from DFunLike.congr_fun he p
  ext k
  simp [markedEntries]

/-- Forget the marked entries after conjugation, for use with the eigenlines. -/
theorem orbit_of_double_frame [IsAlgClosed K]
    (A : Matrix (Fin 2) (Fin 2) F) (m : ι → K)
    (B T : Matrix (Fin 2) (Fin 2) K) (hB : B.det = 1)
    (hT : T = B⁻¹ * A.map (algebraMap F K) * B)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (sample : ∀ p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) F, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0) :
    KatzOrbit F T := by
  subst T
  intro p hp U ht hd
  have hu : IsUnit B.det := by rw [hB]; exact isUnit_one
  rw [Matrix.trace_mul_comm _ B, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul] at ht
  simp [Matrix.det_mul, Matrix.det_nonsing_inv, hB] at hd
  exact (unmarkedEval m U p).symm.trans
    (frobenius_relation_transfer A m B hB hsep sample _
      ((unmarkedEval m _ p).trans hp) m U ht hd)

end Q484.Crystal
