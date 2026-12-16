import Q484.Main.WordFieldSize

namespace Q484.TraceFull

/-- Supply both the integer dimensions of the initial array and the
logarithmic dimension used by the comparison theorem. -/
theorem widthExtras {bits d U : ℕ}
    (hwidth : (bits:ℝ) + Real.logb 2 d ≤ (U:ℝ)/2)
    (hd : 0 < d) (hu : 40 ≤ U) :
    bits ≤ U ∧ d ≤ 2^U ∧
      3*(bits:ℝ) + 2*(Real.log d / Real.log 2) ≤ 2*(U:ℝ) := by
  have hd1 : 1 ≤ (d:ℝ) := by exact_mod_cast (show 1 ≤ d from hd)
  have hlog : 0 ≤ Real.logb 2 d :=
    div_nonneg (Real.log_nonneg hd1) (Real.log_nonneg (by norm_num))
  have hU : 40 ≤ (U:ℝ) := by exact_mod_cast hu
  refine ⟨?_,?_,?_⟩
  · exact_mod_cast (show (bits:ℝ) ≤ (U:ℝ) by linarith)
  · have h : (d:ℝ) ≤ (2:ℝ)^(U:ℝ) :=
      (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp
        (by linarith [Nat.cast_nonneg (α:=ℝ) bits])
    rw [Real.rpow_natCast] at h
    exact_mod_cast h
  · rw [Real.logb] at hlog hwidth
    linarith

theorem fieldExtras {F : Type} [Field F] [NumberField F] {m e : ℕ}
    (hfield : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^e) :
    Fintype.card (F →ₐ[ℚ] ℂ) ≤ m^e := by
  rw [AlgHom.card]
  have h := (le_add_of_nonneg_right (Q484.Division.rootDiscr_nonneg F)).trans hfield
  exact_mod_cast h

end Q484.TraceFull
