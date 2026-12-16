import Q484.Readout.NodeEval
import Q484.Readout.NodeTranslate

namespace Q484.Readout
open Filter MvPolynomial Q484.Main

theorem node_growth {ι : Type} [Fintype ι] [DecidableEq ι] (k : ℕ) (τ : ℂ)
    (U : Matrix ι ι ℂ) (b : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℂ) (D : ℕ) :
    ∃ d : ℕ, ∀ᶠ m : ℕ in atTop, ∀ z : ι → ℂ, ‖z‖ ≤ (m : ℝ)^D →
      ‖translate k τ U b z‖ ≤ (m : ℝ)^d ∧ ‖aeval z f / aeval a f‖ ≤ (m : ℝ)^d := by
  obtain ⟨r, hr⟩ := eventually_norm_translate_le k τ U b D
  obtain ⟨s, hs⟩ := nodeEval_bound f a D
  refine ⟨max r s, ?_⟩
  filter_upwards [hr, hs, eventually_ge_atTop 1] with m h₁ h₂ hm
  intro z hz
  have h : (1 : ℝ) ≤ m := by exact_mod_cast hm
  exact ⟨(h₁ z hz).trans (pow_le_pow_right₀ h (le_max_left ..)),
    (h₂ z hz).trans (pow_le_pow_right₀ h (le_max_right ..))⟩

end Q484.Readout
