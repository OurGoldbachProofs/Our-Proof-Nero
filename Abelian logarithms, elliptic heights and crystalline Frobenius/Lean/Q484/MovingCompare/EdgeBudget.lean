import Q484.Spectral.StationAbscissa
import Q484.Spectral.NetworkSaving

namespace Q484.MovingCompare
open Q484.Spectral

private theorem projection_le_length (x : ℕ → ℝ) (η : ℝ) (s i : ℕ) :
    stationProjection x s i ≤ stationLength x η s i := by
  have h (a b : ℝ) : a ≤ Real.sqrt (a^2 + b^2) := by
    refine (le_abs_self a).trans ?_
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg b))
  unfold stationProjection stationLength
  split <;> exact h _ _

theorem edge_budget {s : ℕ} {U C H : ℝ} (hs : 0 < s) (hu : 8 ≤ U)
    (hsU : (s : ℝ) ≤ U) {d : ℕ} (hd : 0 < d)
    (hdim : C + H ≤ (s : ℝ) + Real.log d / Real.log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ (s : ℝ)-2*H) (i : ℕ) :
    edgeExpense s (stationAbscissa s U) U C H i ≤
      edgeExpense s (stationAbscissa s U) U
        ((s : ℝ) + Real.log d / Real.log 2 + (U ^ 100)⁻¹ - ((s : ℝ)-1)/2)
        (((s : ℝ)-1)/2) i := by
  have hp : 0 ≤ stationProjection (stationAbscissa s U) s i := by
    obtain ⟨_,hend,_,_,hmono⟩ := stationAbscissa_bounds hs hu hsU
    unfold stationProjection
    rcases lt_trichotomy i s with h | h | h
    · rw [ite_eq_right h.ne]
      exact sub_nonneg.mpr (hmono i h)
    · subst i
      rw [ite_eq_left rfl,hend]
      norm_num
    · have hi : i ≠ 0 := by omega
      have hU : 0 < U := by linarith
      rw [ite_eq_right h.ne']
      simp only [stationAbscissa, ite_eq_right (Nat.succ_ne_zero i), ite_eq_right hi,
        Nat.cast_add, Nat.cast_one]
      exact le_trans (show 0 ≤ (U^3)⁻¹ / s by positivity) (le_of_eq (by ring))
  have hL := projection_le_length (stationAbscissa s U) (U^20)⁻¹ s i
  unfold edgeExpense
  linarith only [mul_le_mul_of_nonneg_left hdim hp,
    mul_le_mul_of_nonneg_left (show H ≤ ((s : ℝ)-1)/2 by linarith only [hgap])
      (sub_nonneg.mpr hL)]

end Q484.MovingCompare
