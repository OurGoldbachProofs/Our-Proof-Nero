import Q484.Stopping.SelectedTarget
import Q484.Stopping.TargetCoeffScale
import Q484.Stopping.TargetMinor
import Q484.Stopping.TargetCramer
import Q484.Scales.Base

namespace Q484.Stopping
open Q484.Main Q484.Scales Q484.Readout Filter
open scoped Classical

set_option maxHeartbeats 2500000 in
theorem selected_coefficients {ι : Type} [Fintype ι] [DecidableEq ι]
    {k : ℕ} {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ}
    {p b d : ℕ} {j q : ℕ → ℕ} (hb : 0 < b)
    (hs : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) (a : ℝ) :
    ∀ᶠ r in atTop,
      let F := stageSystem k τ U v d (level b d) (cutoff b) r (j r)
      let P := primeWindowSet (window b r (j r))
      let m := sampledIndex F P (q r)
      let D := degree b r (j r)
      ∀ {w : ℕ} (A : Matrix (Fin k → Letter ι) (Fin w) ℤ)
        (B : Matrix (Fin w) (Fin k → Letter ι) ℤ),
      w ≤ d → B * A = 1 → (∀ i y, |A y i| ≤ (2:ℤ)^Scales.count b r (j r)) →
      equationSpace ℚ F = Submodule.span ℚ (Set.range fun i => fun y => (A y i : ℚ)) →
      ∃ u : Fin w → ℂ, (∀ i, ‖u i‖ ≤ (2:ℝ)^(m^2)) ∧
        ∀ g, ‖sample k τ U v g - ∑ i, (A g i : ℂ) * u i‖ ≤
          (2:ℝ)^(-4 * precision a m D) / 2 := by
  filter_upwards [hs,selected_target hb hs a,eventually_ge_atTop 1,
    target_coeff_scale (selected_scales hb hs).1 d (‖sample k τ U v‖ + 1)]
    with r sel near hr size
  intro F P m D w A B hw hBA hA hQ
  obtain ⟨u,hu⟩ := near A hQ
  have err : ∀ g, ‖sample k τ U v g - ∑ i, (A g i : ℂ) * u i‖ ≤
      (2:ℝ)^(-4 * precision a m D) / 2 := fun g =>
    (le_mul_of_one_le_right (norm_nonneg _) (show 1 ≤ (2:ℝ)^(m^3) from one_le_pow₀ (by norm_num))).trans (hu g)
  refine ⟨u,?_,err⟩
  obtain ⟨f,hf⟩ := target_minor A B hBA
  have hstep : step b (j r) ≤ cap b d :=
    (Nat.le_mul_of_pos_left _ (show 0 < 8*b by omega)).trans (cap_gt hb sel.stage.le).le
  have hl : Scales.count b r (j r) ≤ level b d r :=
    (Nat.pow_le_pow_right hr hstep).trans (Nat.lt_two_pow_self (n := r^cap b d)).le
  have hc : Scales.count b r (j r) ≤ m :=
    (hl.trans (stageSize_ge _ _ _ (one_le_pow₀ (by decide)))).trans sel.sampling.2.2.2.1
  have hp : 0 ≤ precision a m D := by unfold precision; positivity
  have he : (2:ℝ)^(-4 * precision a m D) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by norm_num) (by linarith)
  intro t
  refine (target_cramer _ hf u (show 1 ≤ (2:ℝ)^m from one_le_pow₀ (by norm_num)) ?_ ?_ t).trans
    (size.2 w hw)
  · intro i l
    change ‖(A (f i) l : ℂ)‖ ≤ (2:ℝ)^m
    rw [Complex.norm_intCast]
    apply le_trans _ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hc)
    exact_mod_cast hA l (f i)
  · intro i
    have e := err (f i)
    rw [norm_sub_rev] at e
    exact (norm_le_norm_sub_add _ (sample k τ U v (f i))).trans
      ((add_le_add (e.trans (by linarith : (2:ℝ)^(-4 * precision a m D) / 2 ≤ 1))
        (norm_le_pi_norm (sample k τ U v) (f i))).trans ((add_comm _ _).le.trans size.1))

end Q484.Stopping

