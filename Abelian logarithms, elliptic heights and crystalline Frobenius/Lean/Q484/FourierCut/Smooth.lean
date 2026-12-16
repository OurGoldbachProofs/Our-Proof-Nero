import Mathlib

open MeasureTheory Set
open scoped Interval

namespace Q484.FourierCut

noncomputable section

def average (r : ℝ) (f : ℝ → ℂ) (x : ℝ) : ℂ :=
  (2 * r)⁻¹ • ∫ t in x-r..x+r, f t

theorem average_eq (r : ℝ) (f : ℝ → ℂ) (x : ℝ) :
    average r f x = (2 * r)⁻¹ • ∫ t in -r..r, f (x+t) := by
  rw [average, intervalIntegral.integral_comp_add_left, sub_eq_add_neg]

def smooth (r : ℝ) (q : ℕ) (f : ℝ → ℂ) := (average r)^[q] f

theorem smooth_succ (r : ℝ) (q : ℕ) (f : ℝ → ℂ) :
    smooth r (q+1) f = average r (smooth r q f) :=
  Function.iterate_succ_apply' _ _ _

theorem average_hasDerivAt {f : ℝ → ℂ} (hf : Continuous f) (r x : ℝ) :
    HasDerivAt (average r f) ((2*r)⁻¹ • (f (x+r) - f (x-r))) x := by
  have h (y : ℝ) : HasDerivAt (fun z => ∫ t in (0:ℝ)..z, f t) (f y) y :=
    intervalIntegral.integral_hasDerivAt_right (hf.intervalIntegrable _ _)
      (hf.stronglyMeasurableAtFilter _ _) hf.continuousAt
  have he : average r f = fun y =>
      (2*r)⁻¹ • ((∫ t in (0:ℝ)..y+r, f t) - ∫ t in (0:ℝ)..y-r, f t) := by
    funext y
    unfold average
    congr 1
    exact (eq_sub_iff_add_eq').mpr (intervalIntegral.integral_add_adjacent_intervals
      (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _))
  rw [he]
  have hp := (h (x+r)).scomp x ((hasDerivAt_id' x).add_const r)
  have hm := (h (x-r)).scomp x ((hasDerivAt_id' x).sub_const r)
  simpa only [one_smul] using! (hp.sub hm).const_smul ((2*r)⁻¹)

theorem smooth_contDiff {f : ℝ → ℂ} (hf : Continuous f) (r : ℝ) (q : ℕ) :
    ContDiff ℝ q (smooth r q f) := by
  induction q with
  | zero => simpa [smooth] using hf
  | succ q ih =>
    rw [smooth_succ, Nat.cast_succ, contDiff_succ_iff_deriv]
    refine ⟨fun x => (average_hasDerivAt ih.continuous r x).differentiableAt, ?_, ?_⟩
    · simp
    · rw [show deriv (average r (smooth r q f)) =
          fun x => (2*r)⁻¹ • (smooth r q f (x+r) - smooth r q f (x-r)) from
          funext fun x => (average_hasDerivAt ih.continuous r x).deriv]
      exact ((ih.comp (contDiff_id.add contDiff_const)).sub
        (ih.comp (contDiff_id.sub contDiff_const))).const_smul _

theorem average_iterated {f : ℝ → ℂ} {a : ℕ} (hf : ContDiff ℝ a f) (r : ℝ) :
    iteratedDeriv (a+1) (average r f) = fun x =>
      (2*r)⁻¹ • (iteratedDeriv a f (x+r) - iteratedDeriv a f (x-r)) := by
  induction a with
  | zero =>
    funext x
    simpa using (average_hasDerivAt hf.continuous r x).deriv
  | succ a ih =>
    rw [iteratedDeriv_succ, ih (hf.of_le (by norm_cast; omega))]
    funext x
    have h (y : ℝ) : HasDerivAt (iteratedDeriv a f) (iteratedDeriv (a+1) f y) y := by
      rw [iteratedDeriv_succ]
      exact (hf.differentiable_iteratedDeriv a (by exact_mod_cast Nat.lt_succ_self a) y).hasDerivAt
    have hp := (h (x+r)).scomp x ((hasDerivAt_id' x).add_const r)
    have hm := (h (x-r)).scomp x ((hasDerivAt_id' x).sub_const r)
    simpa only [one_smul] using! ((hp.sub hm).const_smul ((2*r)⁻¹)).deriv

theorem smooth_bound {f : ℝ → ℂ} {B r : ℝ} (hf : Continuous f)
    (hb : ∀ x, ‖f x‖ ≤ B) (hr : 0 < r) {a q : ℕ} (ha : a ≤ q) (x : ℝ) :
    ‖iteratedDeriv a (smooth r q f) x‖ ≤ B * (1 / r)^a := by
  induction q generalizing a x with
  | zero =>
    obtain rfl := Nat.eq_zero_of_le_zero ha
    simpa [smooth] using hb x
  | succ q ih =>
    rw [smooth_succ]
    cases a with
    | zero =>
      rw [iteratedDeriv_zero, pow_zero, mul_one, average, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity : 0 < (2*r)⁻¹), inv_mul_le_iff₀ (by positivity : 0 < 2*r)]
      have h : ∀ y, ‖smooth r q f y‖ ≤ B := fun y => by
        simpa using ih (Nat.zero_le q) y
      refine (intervalIntegral.norm_integral_le_of_norm_le_const
        (a := x-r) (b := x+r) (f := smooth r q f) (C := B) (fun y _ => h y)).trans ?_
      rw [show x+r-(x-r) = 2*r by ring, abs_of_pos (by positivity : 0 < 2*r)]
      exact le_of_eq (by ring)
    | succ a =>
      have h := Nat.le_of_succ_le_succ ha
      rw [average_iterated (a := a) ((smooth_contDiff hf r q).of_le (by exact_mod_cast h)),
        norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : 0 < (2*r)⁻¹),
        inv_mul_le_iff₀ (by positivity : 0 < 2*r)]
      refine (norm_sub_le _ _).trans ((add_le_add (ih h (x+r)) (ih h (x-r))).trans ?_)
      rw [pow_succ]
      exact le_of_eq (by field_simp; ring)

end
end Q484.FourierCut
