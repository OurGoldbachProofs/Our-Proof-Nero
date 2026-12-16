import Mathlib

namespace Q484.Tensor

variable {D δ v e HZ HA HJ HP bZ bA Δ w l u : ℝ}

theorem probeCancellation_exact (hv : 0 ≤ v) (hv' : v ≤ 1) (he : 0 ≤ e)
    (hZ : HZ ≤ bZ + δ + D) (hA : HA ≤ bA + δ + D)
    (hJ : HJ ≤ Δ + δ + D) (hP : HP = w - D) :
    (1-v)*HZ + v*HA + e*HJ + 3*HP ≤
      (1-v)*bZ + v*bA + e*Δ + (1+e)*δ - (2-e)*D + 3*w := by
  rw [hP]
  refine (add_le_add (add_le_add (add_le_add
    (mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hv'))
    (mul_le_mul_of_nonneg_left hA hv)) (mul_le_mul_of_nonneg_left hJ he))
    (le_refl (3 * (w - D)))).trans (le_of_eq ?_)
  ring

theorem probeCancellation (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (he : 0 ≤ e) (he' : e ≤ 2)
    (hZ : HZ ≤ bZ + δ + D) (hA : HA ≤ bA + δ + D)
    (hJ : HJ ≤ Δ + δ + D) (hP : HP = w - D) :
    (1-v)*HZ + v*HA + e*HJ + 3*HP ≤
      (1-v)*bZ + v*bA + e*Δ + 3*δ + 3*w := by
  refine (probeCancellation_exact hv hv' he hZ hA hJ hP).trans ?_
  linarith only [mul_nonneg (sub_nonneg.mpr he') (add_nonneg hδ hD)]

theorem probeCancellation_le (hv : 0 ≤ v) (hv' : v ≤ 1) (he : 0 ≤ e)
    (hZ : HZ ≤ bZ + δ + D) (hA : HA ≤ bA + δ + D)
    (hJ : HJ ≤ Δ + δ + D) (hP : HP = w - D)
    (hl : v ≤ l + u) (hb : bZ ≤ bA) :
    (1-v)*HZ + v*HA + e*HJ + 3*HP ≤
      (1-min 1 (l+u))*bZ + min 1 (l+u)*bA + e*Δ + (1+e)*δ - (2-e)*D + 3*w := by
  refine (probeCancellation_exact hv hv' he hZ hA hJ hP).trans ?_
  linarith only [mul_nonneg (sub_nonneg.mpr (le_min hv' hl)) (sub_nonneg.mpr hb)]

theorem probeCancellation_sum (hD : 0 ≤ D) (hδ : 0 ≤ δ)
    (hv : 0 ≤ v) (hv' : v ≤ 1) (he : 0 ≤ e) (he' : e ≤ 2)
    (hZ : HZ ≤ bZ + δ + D) (hA : HA ≤ bA + δ + D)
    (hJ : HJ ≤ Δ + δ + D) (hP : HP = w - D)
    (hl : v ≤ l + u) (hb : bZ ≤ bA) :
    (1-v)*HZ + v*HA + e*HJ + 3*HP ≤
      (1-(l+u))*bZ + (l+u)*bA + e*Δ + 3*δ + 3*w := by
  refine (probeCancellation hD hδ hv hv' he he' hZ hA hJ hP).trans ?_
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hb)]

end Q484.Tensor
