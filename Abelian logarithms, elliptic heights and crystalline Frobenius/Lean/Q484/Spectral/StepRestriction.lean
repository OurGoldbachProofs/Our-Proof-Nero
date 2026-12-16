import Q484.Spectral.StepIncidence

namespace Q484.Spectral
open scoped Classical

variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]

set_option maxHeartbeats 800000 in
theorem stepRestriction
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (j : Fin s) (U : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (h : ∀ w (u v : C × H), M w j.rev.val u v =
      wireEnd u.1 v.1 * U (decide (w j.rev = 1)) u.2 v.2 +
      (if decide (w j.rev = 1) then A else B) u v) :
    ∃ X : ∀ i, Matrix (transferInput s d C H i)
        (incidenceBasis (stepSite j) (correctionTarget C H) i) ℂ,
      chainFactor M R L (.inl j) = contractSites X
        (incidenceTensor (stepSite j) (correctionTarget C H) (actualStep U A B)) := by
  obtain ⟨leg, read⟩ := stepReads (d := d) (C := C) (H := H) j
  let D := correctionTarget C H
  let p := stepSite j
  let gather := incidenceRead (E := transferInput s d C H) p D leg
  refine ⟨incidenceMap p D gather, ?_⟩
  rw [middleFactor M R L j U A B h]
  funext z
  unfold contractSites
  rw [Finset.sum_eq_single (fun i => gather i (z i))]
  · simp only [incidenceMap, if_true, Finset.prod_const_one, one_mul]
    exact congrArg (actualStep U A B) (read z).symm
  · intro y _ hy
    obtain ⟨i, hi⟩ := not_forall.mp (mt funext hy)
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [incidenceMap, hi]), zero_mul]
  · simp

end Q484.Spectral
