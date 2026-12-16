import Q484.FourierCut.PoleBall
import Q484.FourierCut.Polynomial

namespace Q484.FourierCut

open Metric

variable {d : ℕ} {σ : Type*} [Fintype σ]

/-- Fixed pole data give one radius constant and a dyadic loss independent
of the retained region. A tube of inverse width at most 2^m adds a*m bits. -/
theorem poleGenerators {K : Set (Fin d → ℂ)} {δ : ℝ} (hk : IsCompact K) (hδ : 0 < δ)
    (a : ℕ) (f g : (Fin d → ℂ) → σ → ℂ) (h : (Fin d → ℂ) → ℂ)
    (hh : AnalyticOnNhd ℂ h (cthickening δ K))
    (hg : ∀ i, AnalyticOnNhd ℂ (fun y => g y i) (cthickening δ K))
    (he : ∀ y ∈ cthickening δ K, h y ≠ 0 → ∀ i, f y i = g y i / h y ^ a) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧ C ≤ 2 ^ b ∧
      ∀ (Ω : Set (Fin d → ℝ)) (η : ℝ), 0 < η → η ≤ 1 →
      (∀ x, η < infDist x Ωᶜ →
        (fun j => (x j : ℂ)) ∈ K ∧ η ≤ ‖h (fun j => (x j : ℂ))‖) →
      0 < η / (2 * C) ∧ 1 ≤ C * (η ^ a)⁻¹ ∧
      generatorBalls f Ω η (η / (2 * C)) (C * (η ^ a)⁻¹) ∧
      ∀ m : ℕ, η⁻¹ ≤ 2 ^ m →
        C * (η ^ a)⁻¹ ≤ (2 : ℝ) ^ (b + m * a) ∧
        generatorBalls f Ω η (η / (2 * C)) ((2 : ℝ) ^ (b + m * a)) := by
  obtain ⟨C, hc, hu⟩ := poleBall hk hδ a f g h hh hg he
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt C (show (1 : ℝ) < 2 by norm_num)
  refine ⟨C, b, hc, hb.le, ?_⟩
  intro Ω η hp hη hx
  have hc' := zero_lt_one.trans_le hc
  have hw : 1 ≤ C * (η ^ a)⁻¹ := by
    rw [← div_eq_mul_inv, le_div_iff₀ (by positivity), one_mul]
    exact (pow_le_one₀ hp.le hη).trans hc
  have hz : generatorBalls f Ω η (η / (2 * C)) (C * (η ^ a)⁻¹) :=
    fun x hdist => hu η hp hη _ (hx x hdist).1 (hx x hdist).2
  refine ⟨by positivity, hw, hz, ?_⟩
  intro m hm
  have hw' : C * (η ^ a)⁻¹ ≤ (2 : ℝ) ^ (b + m * a) := by
    rw [pow_add, pow_mul, ← inv_pow]
    exact mul_le_mul hb.le (pow_le_pow_left₀ (by positivity) hm a) (by positivity) (by positivity)
  exact ⟨hw', fun x hdist => ⟨(hz x hdist).1,
    fun y hy i => ((hz x hdist).2 y hy i).trans hw'⟩⟩

end Q484.FourierCut
