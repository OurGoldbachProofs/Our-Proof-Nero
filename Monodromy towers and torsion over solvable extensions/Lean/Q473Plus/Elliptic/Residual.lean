import Mathlib

namespace Q473Plus.Elliptic.Theta
open Matrix
variable {F : Type*} [Field F]

def wedge (v w : Fin 2 → F) := v 0*w 1 - v 1*w 0

theorem wedge_map (A : Matrix (Fin 2) (Fin 2) F) (v w : Fin 2 → F) :
    wedge (A.mulVec v) (A.mulVec w) = A.det * wedge v w := by
  simp [wedge,Matrix.mulVec,dotProduct,Fin.sum_univ_two,Matrix.det_fin_two]
  ring

theorem wedge_zero (v w : Fin 2 → F) (hv : v ≠ 0) (hw : wedge v w = 0) :
    ∃ a : F, w = a • v := by
  unfold wedge at hw
  by_cases h : v 0 = 0
  · have h1 : v 1 ≠ 0 := by
      intro e
      exact hv (by ext i; fin_cases i <;> simp [e,h])
    have hz : w 0 = 0 := (mul_eq_zero.mp (show v 1 * w 0 = 0 by
      simpa [h] using hw)).resolve_left h1
    refine ⟨w 1/v 1,?_⟩
    ext i
    fin_cases i <;> simp [hz,h,h1]
  · refine ⟨w 0/v 0,?_⟩
    ext i
    fin_cases i
    · simp [h]
    · change w 1 = w 0/v 0 * v 1
      field_simp
      linear_combination hw

theorem shear_fix (A B : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F)
    (hv : v ≠ 0) (ha : A.mulVec v = v) (hb : B.mulVec v = v)
    (db : B.det = 1) (w : Fin 2 → F) :
    A.mulVec (B.mulVec w) - A.mulVec w = B.mulVec w - w := by
  have h := wedge_map B v w
  rw [hb,db,one_mul] at h
  obtain ⟨a,he⟩ := wedge_zero v (B.mulVec w-w) hv (by
    unfold wedge at *
    simp only [Pi.sub_apply]
    linear_combination h)
  rw [← Matrix.mulVec_sub,he,Matrix.mulVec_smul,ha]

theorem shear_commute (A B : Matrix (Fin 2) (Fin 2) F) (v : Fin 2 → F)
    (hv : v ≠ 0) (ha : A.mulVec v = v) (hb : B.mulVec v = v)
    (da : A.det = 1) (db : B.det = 1) : A*B = B*A := by
  apply Matrix.toLin'.injective
  apply LinearMap.ext
  intro w
  simp only [Matrix.toLin'_apply,← Matrix.mulVec_mulVec]
  have e := shear_fix A B v hv ha hb db w
  have f := shear_fix B A v hv hb ha da w
  rw [sub_eq_iff_eq_add.mp e,sub_eq_iff_eq_add.mp f]
  abel

end Q473Plus.Elliptic.Theta
