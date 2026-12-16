import Q484.Crystal.Conjugacy
import Q484.Crystal.Unipotent

namespace Q484.Crystal

open MvPolynomial

variable {ι F K : Type*} [Field F] [Field K] [Algebra F K]

private abbrev M (R : Type*) := Matrix (Fin 2) (Fin 2) R
private abbrev Idx (ι : Type*) := ι ⊕ (Fin 2 × Fin 2)

def markedEntries {R : Type*} (m : ι → R) (B : M R) : Idx ι → R :=
  Sum.elim m (fun ij => B ij.1 ij.2)

private def cofactor {R : Type*} [CommRing R] (B : M R) : M R :=
  !![B 1 1, -B 0 1; -B 1 0, B 0 0]

private lemma cofactor_eq_inv (B : M K) (h : B.det = 1) : cofactor B = B⁻¹ := by
  have hunit : IsUnit B.det := by rw [h]; exact isUnit_one
  have hleft : cofactor B * B = 1 := by
    rw [Matrix.det_fin_two] at h
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [cofactor, Matrix.mul_apply, Fin.sum_univ_two] <;>
      first | ring1 | linear_combination h
  calc
    cofactor B = cofactor B * (B * B⁻¹) := by rw [Matrix.mul_nonsing_inv _ hunit, mul_one]
    _ = B⁻¹ := by rw [← mul_assoc, hleft, one_mul]

private noncomputable def conjugateVars (A : M F) :
    Idx ι → MvPolynomial (Idx ι) F :=
  let B : M (MvPolynomial (Idx ι) F) := Matrix.of fun i j => X (.inr (i,j))
  markedEntries (fun i => X (.inl i)) (cofactor B * A.map C * B)

private lemma conjugateEval (A : M F) (m : ι → K) (B : M K) (h : B.det = 1)
    (p : MvPolynomial (Idx ι) F) :
    aeval (markedEntries m B) (aeval (conjugateVars A) p) =
      aeval (markedEntries m (B⁻¹ * A.map (algebraMap F K) * B)) p := by
  rw [← cofactor_eq_inv B h]
  suffices he :
      (aeval (markedEntries m B)).comp (aeval (conjugateVars A)) =
        (aeval (markedEntries m (cofactor B * A.map (algebraMap F K) * B)) :
          MvPolynomial (Idx ι) F →ₐ[F] K) from DFunLike.congr_fun he p
  ext k
  rcases k with i | ⟨i,j⟩
  · simp [conjugateVars, markedEntries]
  · fin_cases i <;> fin_cases j <;>
      simp [conjugateVars, markedEntries, cofactor, Matrix.mul_apply, Fin.sum_univ_two,
        Matrix.vecMul, dotProduct]

/-- Lines 3138–3144 and 3205–3212. The input is the remaining sampling
obligation for the double frame, stated over the five integral parameters
after polynomial continuation. The conclusion holds on the entire orbit. -/
theorem frobenius_relation_transfer [IsAlgClosed K]
    (A : M F) (m : ι → K) (B : M K) (hB : B.det = 1)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (sample : ∀ p : MvPolynomial (Idx ι) F, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0)
    (p : MvPolynomial (Idx ι) F)
    (hp : aeval (markedEntries m (B⁻¹ * A.map (algebraMap F K) * B)) p = 0)
    (n : ι → K) (T : M K)
    (ht : (A.map (algebraMap F K)).trace = T.trace)
    (hd : (A.map (algebraMap F K)).det = T.det) :
    aeval (markedEntries n T) p = 0 := by
  obtain ⟨P, hP, hPT⟩ := sl2_conjugacy _ _ ht hd hsep
  have hi : (P⁻¹).det = 1 := by simp [Matrix.det_nonsing_inv, hP]
  obtain ⟨z, hz⟩ := fiveShears_surj _ hi
  have he := sample (aeval (conjugateVars A) p) ((conjugateEval A m B hB p).trans hp) n z
  have hinv : (P⁻¹)⁻¹ = P := by
    rw [← cofactor_eq_inv _ hi, ← cofactor_eq_inv _ hP]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [cofactor]
  rw [hz, conjugateEval A n _ hi, hinv, hPT] at he
  exact he

/-- Keeping the original Frobenius matrix fixed still allows arbitrary markings. -/
theorem frobenius_markings [IsAlgClosed K]
    (A : M F) (m : ι → K) (B : M K) (hB : B.det = 1)
    (hsep : (A.map (algebraMap F K)).trace ^ 2 ≠ 4 * (A.map (algebraMap F K)).det)
    (sample : ∀ p : MvPolynomial (Idx ι) F, aeval (markedEntries m B) p = 0 →
      ∀ (n : ι → K) (z : Fin 5 → K), aeval (markedEntries n (fiveShears z)) p = 0)
    (p : MvPolynomial (Idx ι) F)
    (hp : aeval (markedEntries m (B⁻¹ * A.map (algebraMap F K) * B)) p = 0)
    (n : ι → K) :
    aeval (markedEntries n (B⁻¹ * A.map (algebraMap F K) * B)) p = 0 := by
  apply frobenius_relation_transfer A m B hB hsep sample p hp n
  · have hu : IsUnit B.det := by rw [hB]; exact isUnit_one
    rw [Matrix.trace_mul_comm _ B, ← mul_assoc, Matrix.mul_nonsing_inv _ hu, one_mul]
  · simp [Matrix.det_mul, Matrix.det_nonsing_inv, hB]

end Q484.Crystal
