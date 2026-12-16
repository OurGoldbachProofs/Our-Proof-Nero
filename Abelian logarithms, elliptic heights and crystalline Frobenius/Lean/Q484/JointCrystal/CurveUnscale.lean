import Q484.JointCrystal.JetCentral
import Q484.JointCrystal.Kernel

namespace Q484.JointCrystal
open MvPolynomial Q484.Crystal
noncomputable section
variable {ι κ K : Type} [Field K] [CharZero K]

private def undoMarkScale (a : ℤ) :
    ι ⊕ (Fin 2 × Fin 2) → MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ :=
  Sum.elim (fun i => C (a : ℚ)⁻¹ * X (.inl i)) (fun j => X (.inr j))

private theorem undoMarkScale_eval (a : ℤ) (ha : a ≠ 0) (m : ι → K)
    (B : Matrix (Fin 2) (Fin 2) K) (p : MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ) :
    aeval (markedEntries (fun i => (a : K) * m i) B) (aeval (undoMarkScale a) p) =
      aeval (markedEntries m B) p := by
  suffices eq : (aeval (markedEntries (fun i => (a : K) * m i) B)).comp
      (aeval (undoMarkScale a)) = (aeval (markedEntries m B) :
        MvPolynomial (ι ⊕ (Fin 2 × Fin 2)) ℚ →ₐ[ℚ] K) from DFunLike.congr_fun eq p
  ext j
  rcases j with i | j
  · have h : (a : K) ≠ 0 := by exact_mod_cast ha
    simp [undoMarkScale,markedEntries,← mul_assoc,h]
  · simp [undoMarkScale,markedEntries]

theorem integerTests_unscale (a : ℤ) (ha : a ≠ 0) (m : ι → K)
    (B : Matrix (Fin 2) (Fin 2) K)
    (test : integerTests (fun i => (a : K) * m i) B) : integerTests m B := by
  intro p n z hn hz
  apply test (aeval (undoMarkScale a) p) (fun i => a * n i) z
  · simp only [Int.cast_mul]
    rw [undoMarkScale_eval a ha (fun i => (n i : ℂ))]
    exact hn
  · rw [undoMarkScale_eval a ha]
    exact hz

def originalMarks (l : ι → Fin 2 → K) (g : κ → K) : MarkIndex ι κ → K :=
  Sum.elim (fun i => l i.1 i.2) g

theorem originalMarks_tests (a : ℤ) (ha : a ≠ 0) (l : ι → Fin 2 → K) (g : κ → K)
    (B : Matrix (Fin 2) (Fin 2) K)
    (test : integerTests (scaledMarks (a : K) l g) B) : integerTests (originalMarks l g) B := by
  apply integerTests_unscale (-a) (neg_ne_zero.mpr ha)
  have h : (fun i => ((-a : ℤ) : K) * originalMarks l g i) = scaledMarks (a : K) l g := by
    funext i
    rcases i with ⟨i,j⟩ | j <;> simp [originalMarks,scaledMarks]
  rw [h]
  exact test

end
end Q484.JointCrystal
