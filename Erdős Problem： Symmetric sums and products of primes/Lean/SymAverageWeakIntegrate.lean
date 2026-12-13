import Mathlib
open MeasureTheory Filter Topology
namespace Sym.Average
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
theorem weak_integrate (T : ℤ → Ω → Ω) (u v w : Ω → ℂ)
    (hv : Measurable v) (bv : ∀ x, ‖v x‖ ≤ 1)
    (ζ : ℂ) (a : ℕ → Lp ℂ 2 μ)
    (ha : ∀ n, ∀ᵐ x ∂μ, a n x = ζ^n * u (T (-(n:ℤ)) x) * w (T n x))
    (ht : Tendsto (fun N : ℕ => (N:ℂ)⁻¹ • ∑ n ∈ Finset.range N, a n) atTop (𝓝 0)) :
    Tendsto (fun N : ℕ => (N:ℂ)⁻¹ * ∑ n ∈ Finset.range N, ζ^n *
      ∫ x, u (T (-(n:ℤ)) x) * v x * w (T n x) ∂μ) atTop (𝓝 0) := by
  have hv' : MemLp (fun x => star (v x)) 2 μ :=
    MemLp.of_bound (Complex.continuous_conj.measurable.comp hv).aestronglyMeasurable 1 (ae_of_all _ fun x => by simpa using bv x)
  let b := hv'.toLp _
  have h : ∀ n : ℕ, inner ℂ b (a n) = ζ^n *
      ∫ x, u (T (-(n:ℤ)) x) * v x * w (T n x) ∂μ := by
    intro n
    rw [L2.inner_def, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hv'.coeFn_toLp, ha n] with x hx hy
    change inner ℂ (b x) (a n x) = _
    have he : b x = star (v x) := hx
    rw [he, hy, RCLike.inner_apply, show (starRingEnd ℂ) (star (v x)) = v x from star_star _]
    ring
  have l : Tendsto (fun N : ℕ => inner ℂ b ((N:ℂ)⁻¹ • ∑ n ∈ Finset.range N, a n)) atTop (𝓝 (inner ℂ b (0 : Lp ℂ 2 μ))) := (tendsto_const_nhds (x := b)).inner ht
  simpa only [inner_zero_right, inner_smul_right, inner_sum, h] using l

theorem weak_integrate_bound (T : ℤ → Ω → Ω) (u v w : Ω → ℂ)
    (bu : ∀ x, ‖u x‖ ≤ 1) (bv : ∀ x, ‖v x‖ ≤ 1) (bw : ∀ x, ‖w x‖ ≤ 1) (n : ℕ) :
    ‖∫ x, u (T (-(n:ℤ)) x) * v x * w (T n x) ∂μ‖ ≤ 1 := by
  have h : ∀ x, ‖u (T (-(n:ℤ)) x) * v x * w (T n x)‖ ≤ 1 := by
    intro x
    rw [norm_mul,norm_mul]
    exact mul_le_one₀ (mul_le_one₀ (bu _) (norm_nonneg _) (bv _)) (norm_nonneg _) (bw _)
  simpa using norm_integral_le_of_norm_le_const (μ := μ) (f := fun x => u (T (-(n:ℤ)) x) * v x * w (T n x)) (ae_of_all _ h)
#print axioms weak_integrate
#print axioms weak_integrate_bound
end Sym.Average
