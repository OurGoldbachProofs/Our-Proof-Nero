import Q484.Main.Orbit

namespace Q484.Quant
open Q484.Readout Q484.Main Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

/-- Anchor bounds in the order used by assembleLevel. The threshold
does not depend on the moving functional or the common bound M. -/
theorem anchor_uniform (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (a : ι → ℤ) (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ M : ℝ, (m : ℝ) ≤ M → (m : ℝ)^D ≤ M →
      ∀ Φ : PowerSpace ι k →L[ℂ] ℂ, ‖Φ‖ ≤ (m : ℝ)^D →
      c ≤ ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ →
      1 ≤ M ∧ ‖Φ‖ ≤ M ∧ ‖sample k τ U (fun i => (a i : ℂ))‖ ≤ M ∧
      1 ≤ ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ / 2 * M ∧
      ‖translate k τ U b (fun i => (a i : ℂ))‖ ≤ M := by
  have ht : Tendsto (fun m : ℕ => (m : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop 1),
    ht.eventually (eventually_ge_atTop (2 / c)),
    ht.eventually (eventually_ge_atTop ‖sample k τ U (fun i => (a i : ℂ))‖),
    ht.eventually (eventually_ge_atTop ‖translate k τ U b (fun i => (a i : ℂ))‖)]
    with m h1 h2 hz ht'
  intro M hm hd Φ hp hv
  refine ⟨le_trans h1 hm, hp.trans hd, le_trans hz hm, ?_, le_trans ht' hm⟩
  have hM : 0 ≤ M := (Nat.cast_nonneg m).trans hm
  have h₂ := (div_le_iff₀ hc).mp (le_trans h2 hm)
  nlinarith [mul_le_mul_of_nonneg_right hv hM]

/-- A common threshold for the full finite set of possible anchors. -/
theorem anchors_uniform (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (b : ι → ℂ)
    (anchors : Finset (ι → ℤ)) (D : ℕ) {c : ℝ} (hc : 0 < c) :
    ∀ᶠ m : ℕ in atTop, ∀ a ∈ anchors, ∀ M : ℝ, (m : ℝ) ≤ M → (m : ℝ)^D ≤ M →
      ∀ Φ : PowerSpace ι k →L[ℂ] ℂ, ‖Φ‖ ≤ (m : ℝ)^D →
      c ≤ ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ →
      1 ≤ M ∧ ‖Φ‖ ≤ M ∧ ‖sample k τ U (fun i => (a i : ℂ))‖ ≤ M ∧
      1 ≤ ‖Φ (sample k τ U (fun i => (a i : ℂ)))‖ / 2 * M ∧
      ‖translate k τ U b (fun i => (a i : ℂ))‖ ≤ M := by
  exact (eventually_all_finset anchors).mpr fun a _ => anchor_uniform k τ U b a D hc

end Q484.Quant
