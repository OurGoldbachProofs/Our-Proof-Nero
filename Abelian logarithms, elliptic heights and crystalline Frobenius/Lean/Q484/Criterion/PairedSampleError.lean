import Q484.Criterion.CorrectedFrob
import Q484.Criterion.TraceApprox

namespace Q484.Criterion

variable {J : Type} [Fintype J]

theorem pairedSampleError (z z' : J → ℂ) {δ : ℝ}
    (he : ∀ j, ‖z j - z' j‖ ≤ δ) :
    ‖traceVector (fun j => (z j + star (z j)).re) -
      traceVector (fun j => (z' j + star (z' j)).re)‖ ≤
      Real.sqrt (Fintype.card J) * (2 * δ) := by
  cases isEmpty_or_nonempty J with
  | inl h =>
    have eq : (fun j => (z j + star (z j)).re) =
        (fun j => (z' j + star (z' j)).re) := funext fun j => isEmptyElim j
    rw [eq, sub_self]
    simp
  | inr h =>
    obtain ⟨j₀⟩ := h
    have hd := (norm_nonneg _).trans (he j₀)
    apply corrected_frob_bound _ _ (by positivity)
    intro j
    change ‖((z j + star (z j)).re : ℂ) - ((z' j + star (z' j)).re : ℂ)‖ ≤ _
    rw [← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
    have hp : (z j + star (z j)).re - (z' j + star (z' j)).re =
        2 * (z j - z' j).re := by
      simp only [Complex.add_re, Complex.sub_re, Complex.star_def, Complex.conj_re]
      ring
    rw [hp, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact mul_le_mul_of_nonneg_left ((Complex.abs_re_le_norm _).trans (he j)) (by norm_num)

theorem pairedSampleDist (z z' : J → ℂ) {δ : ℝ}
    (he : ∀ j, ‖z j - z' j‖ ≤ δ) :
    dist (traceVector (fun j => (z j + star (z j)).re))
      (traceVector (fun j => (z' j + star (z' j)).re)) ≤
      Real.sqrt (Fintype.card J) * (2 * δ) := by
  rw [dist_eq_norm]
  exact pairedSampleError z z' he

end Q484.Criterion
