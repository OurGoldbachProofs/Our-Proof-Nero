import Q484.Readout.Shear

namespace Q484.Readout

variable {ι K : Type*} [Field K] [Fintype ι] [DecidableEq ι]

noncomputable def jetMatrix (z : ι → K) :=
  LinearMap.toMatrix' (coordinateShear (-z)).toLinearMap

/-- Only the tangent rows change, by multiples of the additive row. -/
theorem jetMatrix_det (z : ι → K) : (jetMatrix z).det = 1 := by
  let c : Unit ⊕ ι ⊕ (ι × ι) → K := Sum.elim (fun _ => 0) (Sum.elim (-z) (fun _ => 0))
  refine (Matrix.det_eq_of_forall_row_eq_smul_add_const
    (B := (1 : Matrix (Unit ⊕ ι ⊕ (ι × ι)) (Unit ⊕ ι ⊕ (ι × ι)) K))
    c (.inl ()) rfl ?_).trans Matrix.det_one
  intro i j
  rw [jetMatrix, LinearMap.toMatrix'_apply]
  rcases i with (_ | i | ij)
  · change (Pi.single j 1 : Unit ⊕ ι ⊕ (ι × ι) → K) (.inl ()) = _
    simp [c, Pi.single_apply, Matrix.one_apply, eq_comm]
  · change (Pi.single j 1 : Unit ⊕ ι ⊕ (ι × ι) → K) (.inr (.inl i)) +
      (Pi.single j 1 : Unit ⊕ ι ⊕ (ι × ι) → K) (.inl ()) * (-z i) = _
    simp [c, Pi.single_apply, Matrix.one_apply, eq_comm, mul_comm]
  · change (Pi.single j 1 : Unit ⊕ ι ⊕ (ι × ι) → K) (.inr (.inr ij)) = _
    simp [c, Pi.single_apply, Matrix.one_apply, eq_comm]

end Q484.Readout

