import Q484.Spectral.SweepNodeCounts

namespace Q484.Spectral
open scoped Classical

theorem latticeProductOrder {r R m n : ℕ} {A : Type} [Fintype A]
    {P : A → FixedPorts r R} (e : Fin m ≃ (Fin r → Fin R) × Fin (R^3))
    (seq : Fin n ≃ SweepNode P) (H : Fin n → ℂ) :
    (∏ i, H i) =
      (∏ j : Fin m, H (seq.symm (sweepCellNode (e j).2 (e j).1))) *
      (∏ a, ∏ k : Fin (R^3), ∏ y : ↥(reachedChecks R (P a).sites),
        H (seq.symm (sweepCheckNode k a y))) := by
  rw [← Equiv.prod_comp (sweepNodeSeq e seq).symm H, Fintype.prod_sum_type, mul_comm]
  refine congrArg₂ (· * ·) rfl ?_
  rw [Fintype.prod_prod_type]
  simp only [Fintype.prod_sigma]
  rw [Finset.prod_comm] <;> rfl

end Q484.Spectral
