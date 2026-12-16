import Q484.Crystal.Columns
import Q484.Crystal.HomBridge
import Q484.Crystal.Generic

namespace Q484.Crystal
open MvPolynomial Matrix

variable {ι κ K : Type*} [Field K]

abbrev MarkIndex (ι κ : Type*) := (ι × Fin 2) ⊕ κ

/-- The coordinates v and Z have already been multiplied by -1/n₀,
an invertible scalar change over the base. -/
def rawFrame (U B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K) : Col ι κ → K
  | .scalar => U.det
  | .log i a => ((U * B) *ᵥ (fun b => m (.inl (i,b)))) a
  | .center j => m (.inr j)
  | .moving a b => (U * B) a b
  | .fixed a b => U a b

variable (F : Type*) [Field F] [Algebra F K]

lemma frame_den (U B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K) :
    aeval (rawFrame U B m) (denominator F) = U.det := by
  simp [denominator, Matrix.det_fin_two, fixedCols, rawFrame]

lemma frame_num (U B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (hB : B.det = 1) (t : MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) :
    aeval (rawFrame U B m) (numerator F t) =
      aeval (rawFrame U B m) (denominator F) * markedEntries m B t := by
  rw [frame_den]
  rcases t with (⟨i,a⟩ | j) | ⟨a,b⟩
  · let v := fun b : Fin 2 => m (.inl (i,b))
    have he : (U * B).adjugate *ᵥ ((U * B) *ᵥ v) = U.det • v := by
      rw [Matrix.mulVec_mulVec, Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec,
        Matrix.det_mul, hB, mul_one]
    have h := congrFun he a
    fin_cases a <;> simpa [numerator, markedEntries, movingCols, rawFrame, v,
      Matrix.adjugate_fin_two, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using h
  · simp [numerator, rawFrame, markedEntries]
  · have he : U.adjugate * (U * B) = U.det • B := by
      rw [← mul_assoc, Matrix.adjugate_mul, Matrix.smul_mul, one_mul]
    have h := congrArg (fun W : Matrix (Fin 2) (Fin 2) K => W a b) he
    fin_cases a <;> fin_cases b <;>
      simpa [numerator, markedEntries, fixedCols, movingCols, rawFrame, Matrix.adjugate_fin_two,
        Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two] using h

/-- The remaining geometric input is a homogeneous vanishing test on
raw direction vectors. The polynomial on the recovered coordinates can
have arbitrary degree and need not be homogeneous. -/
theorem frame_sample (U B : Matrix (Fin 2) (Fin 2) K) (m : MarkIndex ι κ → K)
    (hU : U.det ≠ 0) (hB : B.det = 1)
    (test : ∀ (k : ℕ) (q : MvPolynomial (Col ι κ) F), q.IsHomogeneous (2*k) →
      aeval (rawFrame U B m) q = 0 →
      ∀ (n : MarkIndex ι κ → K) (z : Fin 5 → K), aeval (rawFrame U (fiveShears z) n) q = 0)
    (p : MvPolynomial (MarkIndex ι κ ⊕ (Fin 2 × Fin 2)) F)
    (hp : aeval (markedEntries m B) p = 0) (n : MarkIndex ι κ → K) (z : Fin 5 → K) :
    aeval (markedEntries n (fiveShears z)) p = 0 := by
  exact quadratic_transfer (denominator F) (numerator F) (denominator_homogeneous F)
    (numerator_homogeneous F) _ _ _ _ (frame_num F U B m hB)
    (frame_num F U _ n (fiveShears_det z)) (by rw [frame_den]; exact hU)
    (fun k q hq hz => test k q hq hz n z) p hp

end Q484.Crystal
