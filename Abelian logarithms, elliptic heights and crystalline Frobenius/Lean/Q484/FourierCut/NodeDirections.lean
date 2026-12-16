import Q484.Smooth.FourierDirection

namespace Q484.FourierCut
open Q484.Readout Q484.Main Q484.Smooth

set_option maxHeartbeats 1200000 in
theorem nodeDirections_lift {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (e : (Fin n → ℂ) ≃ₗ[ℂ] V) (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (z : Fin n → ℂ)
    (ξ : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℂ) (a : Option (Fin n)) :
    gridComplexLift e t 0 (0 : Fin 1) a
      (∑ i, ξ i • symbolDirections (shiftBasisMatrix (flattenShift n) e t (t.symm z)) i) =
      (fun i => ξ (Readout.shiftBlock (flattenShift n) a i)) -
        (if a = none then ξ ((flattenShift n).symm (.inl ())) • z else 0) := by
  have h := fourierDirection_lift e t (t.symm z) ξ a
  cases a with
  | none =>
    rw [gridComplexLift_none, fourierDirection_mark, LinearEquiv.apply_symm_apply] at h
    rw [gridComplexLift_none, map_zero, smul_zero, zero_add, if_pos rfl, ← h]
    exact (add_sub_cancel_left _ _).symm
  | some j =>
    rw [gridComplexLift_some] at h
    rw [gridComplexLift_some, if_neg (by simp : some j ≠ none), sub_zero]
    exact h

end Q484.FourierCut
