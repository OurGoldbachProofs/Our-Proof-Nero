import Q484.JointCrystal.CurveBoxFlow
import Q484.JointCrystal.CurveBoxAuxBalls

namespace Q484.JointCrystal
open Matrix Q484.Crystal Q484.Height Q484.FourierCut
noncomputable section
set_option maxHeartbeats 1800000

variable {I : Type} [LinearOrder I] [Fintype (Col I (PairIndex I))]
    [DecidableEq (Col I (PairIndex I))] {d : ℕ}
    (h : Fin d ≃ Col I (PairIndex I)) (U B : Matrix (Fin 2) (Fin 2) ℂ)
    (m : MarkIndex I (PairIndex I) → ℂ) (c : Cross I (PairIndex I) ℂ)

def curveBoxCenterCoeff (z : Fin d → ℂ) (j : PairIndex I) : ℂ :=
  z (h.symm (.center j)) + c (logPart (z ∘ h.symm)) j + z (h.symm .scalar) * m (.inr j)

theorem curveBoxCenterFlow (z : Fin d → ℂ) (j : PairIndex I) :
    (2 * Real.pi * Complex.I) *
      (∑ i, z i • symbolDirections (curveBoxBasis h U B m c) i) (h.symm (.center j)) =
        curveBoxCenterCoeff h m c z j := by
  have he := curveBoxFlow h U B m c 0 z (.center j)
  rw [zero_add, Pi.zero_apply, zero_add] at he
  rw [he, mul_div_cancel₀]
  · rfl
  · exact mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr
      Real.pi_ne_zero)) Complex.I_ne_zero

theorem curveBoxExpFlow_zpow (x z : Fin d → ℂ) (j : PairIndex I × Bool) (n : ℤ) :
    fderiv ℂ (fun y => curveBoxAuxExp h (2 * Real.pi * Complex.I) y j ^ n) x
      (∑ i, z i • symbolDirections (curveBoxBasis h U B m c) i) =
    (n : ℂ) * (if j.2 then (1 : ℂ) else -1) * curveBoxCenterCoeff h m c z j.1 *
      curveBoxAuxExp h (2 * Real.pi * Complex.I) x j ^ n := by
  let L : (Fin d → ℂ) →L[ℂ] ℂ :=
    ((n : ℂ) * (if j.2 then (2 * Real.pi * Complex.I) else -(2 * Real.pi * Complex.I))) •
      ContinuousLinearMap.proj (h.symm (.center j.1))
  have he : (fun y => curveBoxAuxExp h (2 * Real.pi * Complex.I) y j ^ n) =
      (fun y => Complex.exp (L y)) := by
    funext y
    simp only [curveBoxAuxExp, L, ContinuousLinearMap.smul_apply, smul_eq_mul,
      ContinuousLinearMap.proj_apply, mul_assoc, Complex.exp_int_mul]
  rw [he, (L.hasFDerivAt.cexp).fderiv, ← congrFun he x, ← curveBoxCenterFlow h U B m c z j.1]
  simp only [ContinuousLinearMap.smul_apply, smul_eq_mul, L, ContinuousLinearMap.proj_apply]
  split <;> ring

theorem curveBoxExpFlow (x : Fin d → ℂ) (i : Fin d) (j : PairIndex I × Bool) :
    fderiv ℂ (fun y => curveBoxAuxExp h (2 * Real.pi * Complex.I) y j) x
      (symbolDirections (curveBoxBasis h U B m c) i) =
    (if j.2 then (1 : ℂ) else -1) * curveBoxCenterCoeff h m c (Pi.single i 1) j.1 *
      curveBoxAuxExp h (2 * Real.pi * Complex.I) x j := by
  have he := curveBoxExpFlow_zpow h U B m c x (Pi.single i 1) j 1
  have hs : (∑ k, (Pi.single i (1:ℂ) : Fin d → ℂ) k •
      symbolDirections (curveBoxBasis h U B m c) k) =
      symbolDirections (curveBoxBasis h U B m c) i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro k _ hk
      simp [Pi.single_eq_of_ne hk]
    · simp
  simpa only [hs, zpow_one, Int.cast_one, one_mul] using he

end
end Q484.JointCrystal

