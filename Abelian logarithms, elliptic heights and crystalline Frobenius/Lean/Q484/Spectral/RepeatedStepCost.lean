import Q484.Spectral.StepRestriction

namespace Q484.Spectral
open scoped Classical

variable {s d r : ℕ} {C H : Type} [Fintype C] [Fintype H] [DecidableEq C]

set_option maxHeartbeats 800000 in
theorem repeatedStepCost
    (U : (Fin s → Fin 2) → ℕ → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (j : Fin s)
    (bit : ∀ w w' : Fin s → Fin 2, w j.rev = w' j.rev →
      U w j.rev.val = U w' j.rev.val ∧ B w j.rev.val = B w' j.rev.val)
    (rank : ∀ w, (B w j.rev.val).rank ≤ r)
    (σ : ((∀ i, transferInput s d C H i) → ℂ) → ℝ)
    (φ : FourTensor (correctionTarget C H) → ℝ)
    (mono : ∀ (X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ) T,
      σ (contractSites X (incidenceTensor (stepSite j) (correctionTarget C H) T)) ≤ φ T)
    (bound : ℝ)
    (step : ∀ V (A D : Matrix (C × H) (C × H) ℂ), A.rank ≤ r → D.rank ≤ r →
      φ (actualStep V A D) ≤ bound) :
    σ (chainFactor (fun w i => Matrix.kronecker (1 : Matrix C C ℂ) (U w i) + B w i)
      R L (.inl j)) ≤ bound := by
  let V : Bool → Matrix H H ℂ := fun b => U (fun _ => if b then 1 else 0) j.rev.val
  let A := B (fun _ => 1) j.rev.val
  let D := B (fun _ => 0) j.rev.val
  have form (w : Fin s → Fin 2) (u v : C × H) :
      (Matrix.kronecker (1 : Matrix C C ℂ) (U w j.rev.val) + B w j.rev.val) u v =
      wireEnd u.1 v.1 * V (decide (w j.rev = 1)) u.2 v.2 +
        (if decide (w j.rev = 1) then A else D) u v := by
    by_cases h : w j.rev = 1
    · obtain ⟨hu, hb⟩ := bit w (fun _ => 1) h
      rw [hu, hb]
      simp [h, V, A, Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply, wireEnd]
    · have hz : w j.rev = 0 := by omega
      obtain ⟨hu, hb⟩ := bit w (fun _ => 0) hz
      rw [hu, hb]
      simp [h, V, D, Matrix.kronecker, Matrix.kroneckerMap, Matrix.one_apply, wireEnd]
  obtain ⟨X, he⟩ := stepRestriction
    (fun w i => Matrix.kronecker (1 : Matrix C C ℂ) (U w i) + B w i) R L j V A D form
  rw [he]
  exact (mono X _).trans (step V A D (rank _) (rank _))

end Q484.Spectral

