import Q484.Signed.RestrictedDet
import Q484.Signed.CMExtend
import Q484.Signed.CMEval

namespace Q484.Signed
open MvPolynomial Matrix
variable {ι κ K : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype κ] [DecidableEq κ] [Nonempty κ]

noncomputable def cmFormValue {L : Type*} [Field L] [Algebra K L]
    (C : Matrix ι κ K) (c : K) (q : ι → L) (H : Sym2 ι → L) : L :=
  ((C.map (algebraMap K L))ᵀ * (Matrix.of fun i j =>
    H s(i,j) + algebraMap K L c * (q i * q j)) * C.map (algebraMap K L)).det

theorem cmPolynomial {L : Type*} [Field L] [Algebra K L]
    {W : Submodule K (ι → K)} (b : Module.Basis κ K W) (c : K)
    (C : Matrix ι κ K) (hc : ∀ i j, C i j = (b j).val i) :
    ∃ p : MvPolynomial (ι ⊕ Sym2 ι) K, Irreducible p ∧
      (∀ (q : ι → L) (H : Sym2 ι → L), aeval (Sum.elim q H) p = cmFormValue C c q H) ∧
      (∀ (q : ι → K) (H : Matrix ι ι K) (hs : H.IsSymm),
        aeval (Sum.elim q (Sym2.lift ⟨fun i j => H i j, fun i j => hs.apply j i⟩)) p =
          (Cᵀ * (H + c • vecMulVec q q) * C).det) := by
  obtain ⟨B,D,e,h,h',he⟩ := cm_extend_basis W b
  refine ⟨restrictedDet B D h h' e c, restrictedDet_irreducible B D h h' e c, ?_, ?_⟩
  · intro q H
    unfold restrictedDet cmFormValue
    rw [cmEval_block_det_ext]
    apply congrArg Matrix.det
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, transpose_apply, Matrix.map_apply, he, hc]
  · intro q H hs
    unfold restrictedDet
    rw [cmEval_block_det]
    apply congrArg Matrix.det
    ext i j
    simp only [submatrix_apply, Matrix.mul_apply, transpose_apply, he, hc,
      Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, vecMulVec]
    rfl

end Q484.Signed
