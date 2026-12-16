import Q484.SignedFull.RationalTripleBasis
namespace Q484.Signed
open Module Matrix
variable {ι κ τ M L : Type} [Field M] [Field L] [Algebra M L]
    [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [Fintype τ] [DecidableEq τ]

private theorem cmZeroChange {W : Submodule M (ι → M)} (b : Basis κ M W) (d : Basis τ M W)
    (c : M) (q : ι → L) (H : Sym2 ι → L)
    (h : cmFormValue (cmColumns b) c q H = 0) :
    cmFormValue (cmColumns d) c q H = 0 := by
  let e := d.indexEquiv b
  let D := d.reindex e
  have he : cmFormValue (cmColumns D) c q H = cmFormValue (cmColumns d) c q H := by
    unfold cmFormValue
    refine Eq.trans ?_ (Matrix.det_submatrix_equiv_self e.symm _)
    apply congrArg Matrix.det
    ext i j
    simp [D, cmColumns, Matrix.mul_apply]
  rw [← he]
  let C := (b.toMatrix D).map (algebraMap M L)
  have eq : (cmColumns D).map (algebraMap M L) = (cmColumns b).map (algebraMap M L) * C := by
    ext i j
    have hcol := congrFun (congrArg W.subtype (b.sum_repr (D j))) i
    simp only [map_sum, map_smul, Submodule.subtype_apply, Finset.sum_apply,
      Pi.smul_apply, smul_eq_mul] at hcol
    simp only [C, cmColumns, Matrix.map_apply, Matrix.of_apply, Matrix.mul_apply,
      Basis.toMatrix_apply, ← hcol, map_sum, map_mul]
    exact Finset.sum_congr rfl fun k _ => mul_comm _ _
  unfold cmFormValue at h ⊢
  rw [eq, Matrix.transpose_mul, Matrix.mul_assoc Cᵀ, ← Matrix.mul_assoc _ _ C,
    Matrix.mul_assoc Cᵀ, Matrix.det_mul, Matrix.det_mul, h, mul_zero, zero_mul]

theorem rationalExtend_det [CharZero M] {U : Submodule ℚ (ι → ℚ)} (b : Basis κ ℚ U)
    (c : M) (q : ι → L) (H : Sym2 ι → L) :
    cmFormValue ((cmColumns b).map (algebraMap ℚ M)) c q H = 0 ↔
      cmFormValue (cmColumns (finBasis M (rationalExtend M U))) c q H = 0 := by
  obtain ⟨d,hd⟩ := rationalExtend_basis M b
  rw [← hd]
  exact ⟨cmZeroChange d _ c q H, cmZeroChange _ d c q H⟩

end Q484.Signed
