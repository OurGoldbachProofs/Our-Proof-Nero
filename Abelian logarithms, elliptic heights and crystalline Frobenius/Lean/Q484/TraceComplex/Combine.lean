import Q484.TraceFull.Conclusion
import Q484.TraceFull.OriginalFrob
import Q484.TraceFull.Joint

namespace Q484.TraceComplex
open Q484.TraceFull Q484.Criterion Q484.Spectral Q484.Smooth NumberField
open scoped NumberField Classical

theorem archEntry {F : Type} [Field F] [NumberField F]
    {G : Ideal (𝓞 F)} (hG : G ≠ ⊥) {z : ℂ} {H : ℝ}
    (h : normalizedLogNorm G / Real.log 2 + Real.logb 2 (max 1 ‖z‖) ≤ H) :
    ‖z‖ ≤ (2:ℝ)^H := by
  have hn : 0 ≤ normalizedLogNorm G := by
    have hpos : 0 < Ideal.absNorm G :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hG)
    exact div_nonneg (Real.log_nonneg (by exact_mod_cast Nat.succ_le_of_lt hpos))
      (Nat.cast_nonneg _)
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [Real.logb, ← add_div, div_le_iff₀ hl] at h
  refine (le_max_right (1:ℝ) _).trans ?_
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.log_le_iff_le_exp (by positivity)]
  linarith

theorem traceRaw {F J : Type} [Field F] [NumberField F] [Fintype J]
    (ξ : F) (A : J → F) :
    traceVector (fun j => (Algebra.trace ℚ F (ξ * A j) : ℝ)) = rawVector ξ A := by
  ext j : 1
  simpa [traceVector, rawVector, rawTraceArray] using
    rawTraceArray_embeddings (L := Unit) ∅ (fun _ => ∅) ξ A (fun _ _ => 0)
      (fun _ _ _ => 0) j

theorem combineTrace {J : Type} [Fintype J] (Y G rounded : J → ℝ)
    (original actual model : EuclideanSpace ℂ J) {a b c : ℝ}
    (ha : ‖traceVector Y - original‖ ≤ a)
    (hb : ‖traceVector G - original - actual‖ ≤ b)
    (hc : ‖actual - model‖ ≤ c) :
    frob (Y - rounded - G) ≤ a+b+c+‖-model - traceVector rounded‖ := by
  have h := (norm_add_le _ _).trans (add_le_add
    ((norm_sub_le _ _).trans (add_le_add ((norm_sub_le _ _).trans (add_le_add ha hb)) hc))
    (le_refl ‖-model - traceVector rounded‖))
  have he : traceVector (Y - rounded - G) =
      traceVector Y - traceVector rounded - traceVector G := by
    ext j : 1
    simp [traceVector]
  rw [← traceVector_norm, he]
  convert h using 2
  abel

end Q484.TraceComplex
