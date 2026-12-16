import Q484.FourierCut.GridLift

namespace Q484.Tubes
open Q484.Readout Q484.Main Q484.FourierCut

/-- A fixed ball contains the logarithms from all positive grid levels. -/
theorem gridLog_compact {I V : Type} [Fintype I] [DecidableEq I]
    [AddCommGroup V] [Module ℂ V] (e : (I → ℂ) ≃ₗ[ℂ] V)
    (t : V ≃ₗ[ℂ] (I → ℂ)) (mark : V) :
    ∃ R : ℝ, 0 < R ∧ ∀ (N : ℕ) [NeZero N] (x : FullGrid I N) (a : Option I),
      gridLog e t mark x a ∈ Metric.closedBall (0 : I → ℂ) R := by
  let L := gridComplexLift e t mark (0 : Fin 1)
  refine ⟨(∑ a : Option I, ‖L a‖) + 1, by positivity, ?_⟩
  intro N _ x a
  let p : Fin 1 → FullGrid I N := fun _ => x
  let z := fun i => (gridPoint (fullGridFlatten I N 1 p) i : ℂ)
  have hz : ‖z‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    have hi := gridPoint_mem (fullGridFlatten I N 1 p) i
    unfold z
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hi.1]
    exact hi.2.le
  have he : L a z = gridLog e t mark x a :=
    gridComplexLift_gridPoint e t mark p (0 : Fin 1) a
  rw [Metric.mem_closedBall, dist_zero_right, ← he]
  refine ((L a).le_opNorm z).trans ?_
  have hs : ‖L a‖ ≤ ∑ j : Option I, ‖L j‖ :=
    Finset.single_le_sum (f := fun j => ‖L j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ a)
  exact (mul_le_of_le_one_right (norm_nonneg _) hz).trans
    (hs.trans (le_add_of_nonneg_right zero_le_one))

end Q484.Tubes
