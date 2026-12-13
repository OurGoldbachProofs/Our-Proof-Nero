import Mathlib
open Filter Topology
namespace Sym.Average
variable {m : ℕ}
local notation "T" => (Fin m → AddCircle (1 : ℝ))

private theorem extend_weight (a : ℕ → ℂ) (bound : ∀ n, ‖a n‖ ≤ 1)
    (t : T) (S : Set C(T,ℂ)) (dense : (Submodule.span ℂ S).topologicalClosure = ⊤)
    (ha : ∀ f ∈ S, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • t) * a n) atTop (𝓝 0))
    (g : C(T,ℂ)) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, g (n • t) * a n) atTop (𝓝 0) := by
  have aux : ∀ f ∈ Submodule.span ℂ S, Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • t) * a n) atTop (𝓝 0) := by
    intro f hf
    induction hf using Submodule.span_induction with
    | mem f hf => exact ha f hf
    | zero => simp
    | add f g _ _ ih ik =>
      simpa only [ContinuousMap.add_apply, add_mul, Finset.sum_add_distrib, mul_add, add_zero] using ih.add ik
    | smul c f _ ih =>
      simp only [ContinuousMap.smul_apply, smul_eq_mul, mul_assoc, ← Finset.mul_sum]
      simpa only [mul_zero, mul_left_comm c] using ih.const_mul c
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hmem : g ∈ (Submodule.span ℂ S).topologicalClosure := by rw [dense]; trivial
  obtain ⟨f,hf,d⟩ := Metric.mem_closure_iff.mp (show g ∈ closure (↑(Submodule.span ℂ S) : Set C(T,ℂ)) from hmem) _ (half_pos hε)
  rw [dist_eq_norm] at d
  filter_upwards [Metric.tendsto_nhds.mp (aux f hf) _ (half_pos hε), eventually_gt_atTop (0 : ℕ)] with N hN pos
  refine lt_of_le_of_lt (dist_triangle _ ((N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, f (n • t) * a n) _) ?_
  refine lt_of_lt_of_eq (add_lt_add_of_le_of_lt ?_ hN) (add_halves ε)
  rw [dist_eq_norm, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_natCast]
  refine le_trans (mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)) ?_
  have le : ∀ n : ℕ, ‖g (n • t) * a n - f (n • t) * a n‖ ≤ ε / 2 := by
    intro n
    rw [← sub_mul, norm_mul]
    refine (mul_le_of_le_one_right (norm_nonneg _) (bound n)).trans ?_
    exact ((g - f).norm_coe_le_norm (n • t)).trans d.le
  rw [inv_mul_le_iff₀ (by positivity : (0:ℝ) < N)]
  simpa using Finset.sum_le_sum (s := Finset.range N) (fun n _ => le n)

open UnitAddTorus MeasureTheory
theorem continuous_weight (a : ℕ → ℂ) (bound : ∀ n, ‖a n‖ ≤ 1)
    (ha : ∀ z : ℂ, ‖z‖ = 1 → Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, z^n * a n) atTop (𝓝 0))
    (t : T) (χ : T → ℝ) (hc : Continuous χ) :
    Tendsto (fun N : ℕ => (N : ℂ)⁻¹ * ∑ n ∈ Finset.range N, (χ (n • t) : ℂ) * a n) atTop (𝓝 0) := by
  refine extend_weight a bound t _ span_mFourier_closure_eq_top ?_ ⟨fun x => χ x, by fun_prop⟩
  rintro _ ⟨k,rfl⟩
  have norm : ‖mFourier k t‖ = 1 := by
    simp only [mFourier, ContinuousMap.coe_mk, norm_prod, fourier_apply, Circle.norm_coe, Finset.prod_const_one]
  have eq : ∀ n : ℕ, mFourier k (n • t) = mFourier k t ^ n := by
    intro n
    induction n with
    | zero => simp [mFourier]
    | succ n ih =>
      rw [pow_succ, ← ih, succ_nsmul]
      simp only [mFourier, ContinuousMap.coe_mk, Pi.add_apply, fourier_apply, smul_add,
        AddCircle.toCircle_add, Circle.coe_mul, Finset.prod_mul_distrib]
  simp_rw [eq]
  exact ha _ norm

theorem real_weight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : ℤ → Ω → Ω)
    (u v w : Ω → ℝ) (t : T) (χ : T → ℝ)
    (h : Tendsto (fun N : ℕ => (N:ℂ)⁻¹ * ∑ n ∈ Finset.range N, (χ (n • t):ℂ) *
      ∫ x, (u (S (-(n:ℤ)) x):ℂ) * v x * w (S n x) ∂μ) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ x, u (S (-(n:ℤ)) x) * v x * w (S n x) ∂μ) atTop (𝓝 0) := by
  have H : Tendsto (fun N : ℕ => (((N:ℝ)⁻¹ * ∑ n ∈ Finset.range N, χ (n • t) *
      ∫ x, u (S (-(n:ℤ)) x) * v x * w (S n x) ∂μ : ℝ) : ℂ)) atTop (𝓝 0) := by
    simpa only [Complex.ofReal_inv, Complex.ofReal_natCast, Complex.ofReal_mul,
      Complex.ofReal_sum, ← integral_complex_ofReal] using h
  simpa only [Function.comp_def, Complex.ofReal_re, Complex.zero_re] using (Complex.continuous_re.tendsto (0:ℂ)).comp H

theorem reverse_weight {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (S : ℤ → Ω → Ω)
    (u v w : Ω → ℝ) (n : ℕ) :
    (∫ x, w (S (-(-(n:ℤ))) x) * v x * u (S (-(n:ℤ)) x) ∂μ) =
    ∫ x, u (S (-(n:ℤ)) x) * v x * w (S n x) ∂μ := by
  simp only [neg_neg]
  congr 1
  funext x
  ring
#print axioms continuous_weight
#print axioms real_weight
end Sym.Average
