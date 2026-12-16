import Mathlib

namespace Q484.Signed

open Matrix Module

variable {K ι κ : Type*} [Field K] [Fintype ι]

/-- Complete the columns of a basis of the subspace to a change of
basis of the full coordinate space. -/
theorem cm_extend_basis [DecidableEq ι] (W : Submodule K (ι → K))
    (b : Basis κ K W) :
    ∃ (B D : Matrix ι ι K) (e : κ ↪ ι),
      B * D = 1 ∧ D * B = 1 ∧ ∀ i j, B i (e j) = (b j : ι → K) i := by
  classical
  have hi : LinearIndependent K (fun j => (b j : ι → K)) :=
    b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)
  let c := Basis.extend hi.linearIndepOn_id
  let a := Pi.basisFun K ι
  let σ := c.indexEquiv a
  let d := c.reindex σ
  have hmem (j : κ) : (b j : ι → K) ∈ Set.range d := by
    have hm : (b j : ι → K) ∈ Set.range c := by
      unfold c
      rw [Basis.range_extend]
      exact Basis.subset_extend hi.linearIndepOn_id (Set.mem_range_self j)
    obtain ⟨i, hi'⟩ := hm
    exact ⟨σ i, by simp [d, hi']⟩
  choose e he using hmem
  have hinj : Function.Injective e := by
    intro i j hij
    apply hi.injective
    exact (he i).symm.trans ((congrArg d hij).trans (he j))
  refine ⟨a.toMatrix d, d.toMatrix a, ⟨e, hinj⟩,
    Basis.toMatrix_mul_toMatrix_flip _ _, Basis.toMatrix_mul_toMatrix_flip _ _, ?_⟩
  intro i j
  change a.repr (d (e j)) i = _
  rw [he]
  simp [a]

theorem cm_restrict_congruence {W : Submodule K (ι → K)} (b : Basis κ K W)
    {B : Matrix ι ι K} {e : κ ↪ ι}
    (hB : ∀ i j, B i (e j) = (b j : ι → K) i) (H : Matrix ι ι K) :
    (Bᵀ * H * B).submatrix e e =
      (Matrix.of fun i j => (b j : ι → K) i)ᵀ * H *
        (Matrix.of fun i j => (b j : ι → K) i) := by
  ext i j
  simp only [submatrix_apply, Matrix.mul_apply, transpose_apply, of_apply, hB]

end Q484.Signed
