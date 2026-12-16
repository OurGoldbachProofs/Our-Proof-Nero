import Q484.Signed.DirectionBasis
import Q484.Signed.RegulatorCoordinates
import Q484.Height.Pencil

namespace Q484.Signed
open Module Matrix Submodule
open scoped Classical

variable {E L ι κ : Type*} [AddCommGroup E] [Module ℚ E] [Field L] [CharZero L]
  [Fintype κ] [DecidableEq κ] (q : E →ₗ[ℚ] L) (H : E →ₗ[ℚ] E →ₗ[ℚ] L)
  {U : Submodule ℚ E}

noncomputable def basisDirection (c : Basis κ ℚ U) (u : Bool) : L :=
  directionDet (Matrix.of fun i j => H (c i) (c j)) (fun i => q (c i)) u

noncomputable def basisPR (c : Basis κ ℚ U) (u : Bool) : L :=
  let B := Matrix.of fun i j => H (c i) (c j)
  let v := fun i => q (c i)
  if u then dotProduct v (B.adjugate.mulVec v) else B.det

theorem basisPR_eq (c : Basis κ ℚ U) (u : Bool) :
    basisPR q H c u = if u then basisDirection q H c true - basisDirection q H c false
      else basisDirection q H c false := by
  have he := Q484.Height.pencil_det (Matrix.of fun i j => H (c i) (c j))
    (fun i => q (c i)) 1
  rw [one_smul, one_mul] at he
  cases u <;> simp [basisPR, basisDirection, directionDet, he]

private theorem basisDirection_reindex {α : Type*} [Fintype α] [DecidableEq α]
    (c : Basis κ ℚ U) (e : κ ≃ α) (u : Bool) :
    basisDirection q H (c.reindex e) u = basisDirection q H c u := by
  let B := Matrix.of fun i j => H (c i) (c j)
  let v := fun i => q (c i)
  cases u
  · have he : (Matrix.of fun i j => H (c.reindex e i) (c.reindex e j)) =
        B.submatrix e.symm e.symm := by
      ext i j
      simp [B]
    simp only [basisDirection, directionDet, Bool.false_eq_true, ↓reduceIte, he]
    exact Matrix.det_submatrix_equiv_self e.symm _
  · have he : (Matrix.of fun i j => H (c.reindex e i) (c.reindex e j)) +
        vecMulVec (fun i => q (c.reindex e i)) (fun i => q (c.reindex e i)) =
        (B + vecMulVec v v).submatrix e.symm e.symm := by
      ext i j
      simp [B, v, vecMulVec]
    simp only [basisDirection, directionDet, ↓reduceIte, he]
    exact Matrix.det_submatrix_equiv_self e.symm _

theorem basisDirection_adapted [Fintype ι] (b : Basis ι ℚ E) (s : Set ι)
    (hs : span ℚ (b '' s) = U) (c : Basis κ ℚ U) :
    ∃ a : ℚ, a ≠ 0 ∧ ∀ u, basisDirection q H c u =
      (algebraMap ℚ L a) ^ 2 * directionDet
        (Matrix.of fun i j : s => H (b i) (b j)) (fun i : s => q (b i)) u := by
  have hr : b '' s = Set.range (fun i : s => b i) := by
    ext x
    constructor
    · rintro ⟨i, hi, rfl⟩
      exact ⟨⟨i,hi⟩, rfl⟩
    · rintro ⟨i, rfl⟩
      exact ⟨i, i.property, rfl⟩
  rw [hr] at hs
  subst U
  have hi : LinearIndependent ℚ (fun i : s => b i) :=
    b.linearIndependent.comp Subtype.val Subtype.val_injective
  let d := Basis.span hi
  let e := c.indexEquiv d
  obtain ⟨M, D, hMD, _, hM⟩ := regulator_basis_change d (c.reindex e)
  have hn : M.det ≠ 0 := by
    have h := congrArg Matrix.det hMD
    rw [Matrix.det_mul, Matrix.det_one] at h
    exact left_ne_zero_of_mul_eq_one h
  have hd (i : s) : (d i : E) = b i := by simp [d, Basis.span_apply]
  have hb (j : s) : (c.reindex e j : E) = ∑ i, M i j • b i := by
    rw [hM j]
    simp [hd]
  obtain ⟨hq, hH⟩ := regulator_coordinates q H (b := fun i : s => b i)
    (b' := fun j : s => (c.reindex e j : E)) (M := M) hb
  refine ⟨M.det, hn, fun u => ?_⟩
  rw [← basisDirection_reindex q H c e u]
  unfold basisDirection
  simp only [Function.comp_def] at hq
  rw [hH, hq, directionDet_change, RingHom.map_det, RingHom.mapMatrix_apply]

theorem basisPR_adapted [Fintype ι] (b : Basis ι ℚ E) (s : Set ι)
    (hs : span ℚ (b '' s) = U) (c : Basis κ ℚ U) :
    let B := Matrix.of fun i j : s => H (b i) (b j)
    let v := fun i : s => q (b i)
    ∃ a : ℚ, a ≠ 0 ∧ ∀ u, basisPR q H c u = (algebraMap ℚ L a) ^ 2 *
      (if u then dotProduct v (B.adjugate.mulVec v) else B.det) := by
  intro B v
  obtain ⟨a, ha, he⟩ := basisDirection_adapted q H b s hs c
  refine ⟨a, ha, fun u => ?_⟩
  rw [basisPR_eq, he, he]
  have hp := Q484.Height.pencil_det B v 1
  rw [one_smul, one_mul] at hp
  cases u
  · rfl
  · change (algebraMap ℚ L a) ^ 2 * (B + vecMulVec v v).det -
        (algebraMap ℚ L a) ^ 2 * B.det = _
    rw [hp, mul_add, add_sub_cancel_left] <;> rfl

end Q484.Signed
