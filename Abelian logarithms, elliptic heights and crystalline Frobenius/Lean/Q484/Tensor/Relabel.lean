import Mathlib

namespace Q484.Tensor

variable {R : Type*} [CommRing R] {d : ℕ}

/-- The tensor basis in lines 259–260 has one coordinate per multi-index. -/
def tensorMatrix (k : ℕ) (g : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin k → Fin d) (Fin k → Fin d) R :=
  Matrix.of fun i j => ∏ r, g (i r) (j r)

theorem tensorMatrix_mul (k : ℕ) (g h : Matrix (Fin d) (Fin d) R) :
    tensorMatrix k (g * h) = tensorMatrix k g * tensorMatrix k h := by
  ext i j
  simp only [tensorMatrix, Matrix.of_apply, Matrix.mul_apply]
  rw [Fintype.prod_sum (κ := fun _ : Fin k => Fin d)
    (fun r l => g (i r) l * h l (j r))]
  simp only [Finset.prod_mul_distrib]

theorem tensorMatrix_one (k : ℕ) :
    tensorMatrix k (1 : Matrix (Fin d) (Fin d) R) = 1 := by
  ext i j
  by_cases hij : i = j
  · subst j
    simp [tensorMatrix]
  · obtain ⟨r, hr⟩ := Function.ne_iff.mp hij
    rw [Matrix.one_apply_ne hij]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (Matrix.one_apply_ne hr)

/-- In particular R can be ZMod (m ^ k), without any field hypothesis. -/
def tensorRelabel (k : ℕ) (g : (Matrix (Fin d) (Fin d) R)ˣ) :
    ((Fin k → Fin d) → R) ≃ₗ[R] ((Fin k → Fin d) → R) where
  toFun := (tensorMatrix k (g : Matrix (Fin d) (Fin d) R)).mulVecLin
  invFun := (tensorMatrix k (↑g⁻¹ : Matrix (Fin d) (Fin d) R)).mulVecLin
  left_inv := by
    intro x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← tensorMatrix_mul,
      Units.inv_mul, tensorMatrix_one, Matrix.one_mulVec]
  right_inv := by
    intro x
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, ← tensorMatrix_mul,
      Units.mul_inv, tensorMatrix_one, Matrix.one_mulVec]
  map_add' := map_add _
  map_smul' := map_smul _

variable {N k : ℕ}

/-- The actual image group S' for either relabelling in lines 352 and 363. -/
def relabelGroup (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) :=
  S.map (tensorRelabel k g).toAddEquiv.toAddMonoidHom

theorem relabelGroup_index (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S : AddSubgroup ((Fin k → Fin d) → ZMod N)) :
    (relabelGroup g S).index = S.index := by
  exact S.index_map_equiv (tensorRelabel k g).toAddEquiv

theorem relabelGroup_sup_index (g : (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (S W : AddSubgroup ((Fin k → Fin d) → ZMod N)) :
    (relabelGroup g S ⊔ relabelGroup g W).index = (S ⊔ W).index := by
  unfold relabelGroup
  rw [← AddSubgroup.map_sup]
  exact relabelGroup_index g (S ⊔ W)

end Q484.Tensor
