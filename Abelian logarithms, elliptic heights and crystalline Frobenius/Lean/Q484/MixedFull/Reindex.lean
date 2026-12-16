import Q484.MixedFull.RhoFin
import Q484.Tensor.Relabel

namespace Q484.Mixed
open Q484.Readout Q484.Main
noncomputable section

variable {R : Type} [CommRing R] {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
    (e : Fin d ≃ Letter ι) (A : (Letter ι → R) ≃ₗ[R] (Letter ι → R))

private theorem reindex_inverse :
    (LinearMap.toMatrix' A.toLinearMap).submatrix e e *
      (LinearMap.toMatrix' A.symm.toLinearMap).submatrix e e = 1 := by
  have h : A.toLinearMap.comp A.symm.toLinearMap = LinearMap.id := by
    apply LinearMap.ext
    intro v
    exact A.apply_symm_apply v
  have hmat : LinearMap.toMatrix' A.toLinearMap *
      LinearMap.toMatrix' A.symm.toLinearMap = 1 := by
    rw [← LinearMap.toMatrix'_comp, h, LinearMap.toMatrix'_id]
  ext i j
  calc
    _ = (LinearMap.toMatrix' A.toLinearMap *
          LinearMap.toMatrix' A.symm.toLinearMap) (e i) (e j) := by
      rw [Matrix.mul_apply, Matrix.mul_apply]
      exact Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by rw [hmat]; simp [Matrix.one_apply]

def reindexUnit : (Matrix (Fin d) (Fin d) R)ˣ where
  val := (LinearMap.toMatrix' A.toLinearMap).submatrix e e
  inv := (LinearMap.toMatrix' A.symm.toLinearMap).submatrix e e
  val_inv := reindex_inverse e A
  inv_val := reindex_inverse e A.symm

theorem reindexUnit_apply (k : ℕ) (v : (Fin k → Fin d) → R) (w : Fin k → Fin d) :
    Q484.Tensor.tensorRelabel k (reindexUnit e A) v w =
      orderedTensor R (Letter ι) k A (fun y => v (e.symm ∘ y)) (e ∘ w) := by
  rw [orderedTensor_apply]
  change (Q484.Tensor.tensorMatrix k (↑(reindexUnit e A) : Matrix (Fin d) (Fin d) R)).mulVec v w = _
  unfold Matrix.mulVec dotProduct
  apply Fintype.sum_equiv (rhoWord e k)
  intro y
  have hy : e.symm ∘ (rhoWord e k y) = y := (rhoWord e k).symm_apply_apply y
  exact congrArg (fun b => Q484.Tensor.tensorMatrix k
    (↑(reindexUnit e A) : Matrix (Fin d) (Fin d) R) w y * v b) hy.symm

end
end Q484.Mixed
