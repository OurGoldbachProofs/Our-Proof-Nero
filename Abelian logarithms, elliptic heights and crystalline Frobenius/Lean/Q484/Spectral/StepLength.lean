import Q484.Spectral.StepGeometry

namespace Q484.Spectral

theorem stepLength {s : ℕ} {U : ℝ} (j : Fin s) (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U) :
    let p := extendedPosition s U ∘ stepSite j
    let x := stationAbscissa s U
    let η := (U^20)⁻¹
    cartesianLength (p (false,false)) (p (true,true)) = stationProjection x s j.rev.val ∧
    cartesianLength (p (false,true)) (p (true,false)) = stationLength x η s j.rev.val ∧
    cartesianLength (p (false,false)) (p (false,true)) ≤ η ∧
    cartesianLength (p (true,false)) (p (true,true)) ≤ η := by
  intro p x η
  obtain ⟨zero, _, bounds, _, mono⟩ := stationAbscissa_bounds
    (Nat.zero_lt_of_lt j.isLt) hu hsize
  have hm : x j.rev.val ≤ x (j.rev.val + 1) := mono _ j.rev.isLt
  have h0 : 0 ≤ x j.rev.val := by
    cases h : j.rev.val with
    | zero => exact zero.ge
    | succ i => exact (bounds i (by omega)).1
  have h1 : x (j.rev.val + 1) ≤ 1/2 := (bounds _ j.rev.isLt).2.2
  have he : 0 ≤ η := by unfold η; positivity
  have pa : p (false,false) = (x j.rev.val, 0) := previousStepPosition j U true
  have pb : p (false,true) = stationPoint η (x j.rev.val) := previousStepPosition j U false
  have pc : p (true,false) = stationPoint η (x (j.rev.val + 1)) := rfl
  have pd : p (true,true) = (x (j.rev.val + 1), 0) := rfl
  rw [pa, pb, pc, pd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [stationProjection, ite_eq_right j.rev.isLt.ne]
    simp only [cartesianLength, sub_self, zero_pow (by decide : 2 ≠ 0), add_zero]
    rw [Real.sqrt_sq_eq_abs, abs_of_nonpos (sub_nonpos.mpr hm), neg_sub]
  · rw [stationLength, ite_eq_right j.rev.isLt.ne]
    unfold cartesianLength stationPoint
    simp only
    congr 1
    ring
  · simp only [cartesianLength, stationPoint, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, zero_sub, neg_sq, Real.sqrt_sq (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) h0)]
    <;> nlinarith only [mul_le_mul_of_nonneg_left (hm.trans h1) he]
  · simp only [cartesianLength, stationPoint, sub_self, zero_pow (by decide : 2 ≠ 0),
      zero_add, sub_zero, Real.sqrt_sq (mul_nonneg
      (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) he) (h0.trans hm))]
    <;> nlinarith only [mul_le_mul_of_nonneg_left h1 he]

end Q484.Spectral
