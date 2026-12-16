import Mathlib

namespace Q484.Signed
open Matrix PowerSeries

theorem signed_root_det {L : Type*} [Field L]
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L)) (p : L) (r : Fin 2 → L)
    (hp : p ≠ 0) (hr : ∀ i, r i ≠ 0) (hne : r 0 ≠ r 1)
    (ha : ∀ j, PowerSeries.constantCoeff (A 0 j) = -(r j ^ 2))
    (hb : ∀ j, PowerSeries.constantCoeff (A 1 j) = p * r j ^ 3) :
    (A.map PowerSeries.constantCoeff).det ≠ 0 := by
  rw [show (A.map PowerSeries.constantCoeff).det =
      p * r 0 ^ 2 * r 1 ^ 2 * (r 0 - r 1) by
    simp only [det_fin_two, Matrix.map_apply, ha, hb]
    ring]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hp (pow_ne_zero _ (hr 0)))
    (pow_ne_zero _ (hr 1))) (sub_ne_zero.mpr hne)

/-- §8, the two constant columns from Sprung's logarithm matrix.
Here r is the reciprocal root, so a*r - p*r² = 1. -/
theorem signed_root_column {L : Type*} [Field L] (a p r : L)
    (hp : p ≠ 0) (he : a * r - p * r ^ 2 = 1) :
    (!![0, 1; -1, -a] * (!![a, p; -1, 0])⁻¹) *ᵥ ![1, -r] =
      ![-(r ^ 2), p * r ^ 3] := by
  let M : Matrix (Fin 2) (Fin 2) L := !![a, p; -1, 0]
  have hm : IsUnit M.det := by
    simp [M, det_fin_two, hp]
  have h : M *ᵥ ![r, -(r ^ 2)] = ![1, -r] := by
    funext i
    fin_cases i <;> simp [M, mulVec, dotProduct, Fin.sum_univ_two]
    linear_combination he
  have hi : M⁻¹ *ᵥ ![1, -r] = ![r, -(r ^ 2)] := by
    rw [← h, mulVec_mulVec, nonsing_inv_mul M hm, one_mulVec]
  rw [← mulVec_mulVec, hi]
  funext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]
  linear_combination r * he

theorem signed_sprung_det {L : Type*} [Field L]
    (A : Matrix (Fin 2) (Fin 2) (PowerSeries L)) (a p : L) (r : Fin 2 → L)
    (hp : p ≠ 0) (he : ∀ i, a * r i - p * r i ^ 2 = 1) (hne : r 0 ≠ r 1)
    (hA : ∀ j, (fun i => constantCoeff (A i j)) =
      (!![0, 1; -1, -a] * (!![a, p; -1, 0])⁻¹) *ᵥ ![1, -r j]) :
    (A.map constantCoeff).det ≠ 0 := by
  have hc (j : Fin 2) := (hA j).trans (signed_root_column a p (r j) hp (he j))
  refine signed_root_det A p r hp ?_ hne (fun j => congrFun (hc j) 0)
    (fun j => congrFun (hc j) 1)
  intro i hi
  simpa [hi] using he i

end Q484.Signed
