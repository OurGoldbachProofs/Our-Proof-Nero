import Mathlib
open MeasureTheory Real
open scoped Real
noncomputable section
namespace Leb
variable {L : ℝ → ℝ → ℝ} {f g u v : ℝ → ℝ}

def bil (L : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) :=
  ∫ t in (-π)..π, ∫ s in (-π)..π, L t s * f t * g s

private abbrev angular : Measure ℝ := volume.restrict (Set.Ioc (-π) π)

private def integrand (L : ℝ → ℝ → ℝ) (f g : ℝ → ℝ) (p : ℝ × ℝ) :=
  L p.1 p.2 * f p.1 * g p.2

private theorem integrand_ok (hL : Continuous (Function.uncurry L)) (hf : Continuous f)
    (hg : Continuous g) : Integrable (integrand L f g) (angular.prod angular) := by
  have hc : Continuous (integrand L f g) :=
    (hL.mul (hf.comp continuous_fst)).mul (hg.comp continuous_snd)
  unfold angular
  rw [Measure.prod_restrict]
  exact (hc.continuousOn.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Set.Ioc_subset_Icc_self Set.Ioc_subset_Icc_self)

private theorem as_product (hL : Continuous (Function.uncurry L)) (hf : Continuous f)
    (hg : Continuous g) :
    bil L f g = ∫ p, integrand L f g p ∂(angular.prod angular) := by
  rw [integral_prod _ (integrand_ok hL hf hg)]
  simp only [bil, intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
  rfl
theorem bil_swap (hL : Continuous (Function.uncurry L)) (sym : ∀ t s, L t s = L s t)
    (hf : Continuous f) (hg : Continuous g) : bil L f g = bil L g f := by
  have h := integral_integral_swap (μ := angular) (ν := angular)
    (f := fun t s => L t s * f t * g s) (integrand_ok hL hf hg)
  unfold bil
  simp only [intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])]
  refine h.trans ?_
  apply integral_congr_ae
  filter_upwards with s
  apply integral_congr_ae
  filter_upwards with t
  rw [sym t s]
  ring

theorem bil_mono2 (hL : Continuous (Function.uncurry L)) (hf : Continuous f)
    (hg : Continuous g) (hu : Continuous u) (hv : Continuous v)
    (hn : ∀ t s, 0 ≤ L t s)
    (p : ∀ t s, f t * g s + f s * g t ≤ u t * v s + u s * v t)
    (sym : ∀ t s, L t s = L s t) : bil L f g ≤ bil L u v := by
  have le : bil L f g + bil L g f ≤ bil L u v + bil L v u := by
    rw [as_product hL hf hg, as_product hL hg hf, as_product hL hu hv, as_product hL hv hu,
      ← integral_add (integrand_ok hL hf hg) (integrand_ok hL hg hf),
      ← integral_add (integrand_ok hL hu hv) (integrand_ok hL hv hu)]
    apply integral_mono ((integrand_ok hL hf hg).add (integrand_ok hL hg hf))
      ((integrand_ok hL hu hv).add (integrand_ok hL hv hu))
    rintro ⟨t,s⟩
    simp only [Pi.add_apply, integrand]
    linarith only [mul_le_mul_of_nonneg_left (p t s) (hn t s)]
  rw [bil_swap hL sym hg hf, bil_swap hL sym hv hu] at le
  linarith

theorem bil_add_left (hL : Continuous (Function.uncurry L)) (hf : Continuous f)
    (hg : Continuous g) (hu : Continuous u) :
    bil L (fun t => f t + g t) u = bil L f u + bil L g u := by
  rw [as_product (f := fun t => f t + g t) hL (hf.add hg) hu, as_product hL hf hu, as_product hL hg hu,
    ← integral_add (integrand_ok hL hf hu) (integrand_ok hL hg hu)]
  apply integral_congr_ae
  filter_upwards with z
  unfold integrand
  ring

theorem bil_smul_left (hL : Continuous (Function.uncurry L)) (hf : Continuous f)
    (hg : Continuous g) (c : ℝ) :
    bil L (fun t => c * f t) g = c * bil L f g := by
  rw [as_product (f := fun t => c * f t) hL ((continuous_const (y := c)).mul hf) hg, as_product hL hf hg,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with z
  unfold integrand
  ring
#print axioms bil_swap
#print axioms bil_mono2
#print axioms bil_add_left
#print axioms bil_smul_left
theorem bil_mass (hL : Continuous (Function.uncurry L)) (hf : Continuous f)
    (hn : ∀ t s, 0 ≤ L t s) (hp : ∀ t, 0 ≤ f t) {C : ℝ} (bound : ∀ t, f t ≤ C) :
    bil L f f ≤ C^2 * ∫ t in (-π)..π, ∫ s in (-π)..π, L t s := by
  have eq : (∫ t in (-π)..π, ∫ s in (-π)..π, L t s) =
      bil L (fun _ => 1) (fun _ => 1) := by simp [bil]
  rw [eq, as_product hL hf hf, as_product hL continuous_const continuous_const,
    ← integral_const_mul]
  apply integral_mono (integrand_ok hL hf hf)
    ((integrand_ok hL continuous_const continuous_const).const_mul _)
  rintro ⟨t,s⟩
  simp only [integrand,mul_one]
  have hc := (hp t).trans (bound t)
  linarith only [mul_le_mul_of_nonneg_left (mul_le_mul (bound t) (bound s) (hp s) hc) (hn t s)]

theorem bil_row (hL : Continuous (Function.uncurry L)) (hf : Continuous f)
    (hg : Continuous g) (hn : ∀ t, 0 ≤ f t) {C : ℝ}
    (bound : ∀ t, (∫ s in (-π)..π, L t s * g s) ≤ C) :
    bil L f g ≤ C * ∫ t in (-π)..π, f t := by
  have hfi : Integrable f angular :=
    ((hf.intervalIntegrable (μ := volume) (-π) π).1)
  have h := integrand_ok hL hf hg
  unfold bil
  simp only [intervalIntegral.integral_of_le (show -π ≤ π by linarith [Real.pi_pos])] at bound ⊢
  rw [← integral_const_mul]
  apply integral_mono h.integral_prod_left (hfi.const_mul _)
  intro t
  change (∫ s, L t s * f t * g s ∂angular) ≤ C * f t
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right (bound t) (hn t))
  rw [← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with s
  ring
#print axioms bil_row
#print axioms bil_mass
end Leb
