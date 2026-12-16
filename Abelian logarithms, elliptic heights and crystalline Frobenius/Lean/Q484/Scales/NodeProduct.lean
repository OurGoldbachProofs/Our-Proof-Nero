import Q484.Scales.Absorption
import Q484.Scales.CriterionBudget

namespace Q484.Scales
open Filter

theorem PaperScale.node_product {m D : ℕ → ℕ} (h : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (a C : ℝ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ i in atTop, ∀ lengths : Fin k → ℕ,
      (∀ t, (lengths t : ℝ) ≤ (m i : ℝ)*(D i : ℝ)^a*smoothR (m i)^C) →
      ((∏ t, lengths t : ℕ) : ℝ) ≤ (2:ℝ)^(smoothR (m i)^z) := by
  filter_upwards [h.precision_square (a/2) C, h.m_top.eventually (grid_size hk (2*k)),
    (h.U_R k 1 hz).def zero_lt_one] with i hs hg hu
  intro lengths hl
  unfold precision at hs
  rw [show 2*(a/2) = a by ring] at hs
  have hl' : ∀ t, lengths t ≤ (m i)^2 := by
    intro t
    exact_mod_cast (hl t).trans hs
  have hp : (∏ t, lengths t) ≤ 2^(auxU k (m i)) := by
    calc
      _ ≤ ∏ _t : Fin k, (m i)^2 :=
        Finset.prod_le_prod₀ (fun _ _ => Nat.zero_le _) (fun t _ => hl' t)
      _ = (m i)^(2*k) := by simp [pow_mul]
      _ ≤ _ := hg
  have hu' : (auxU k (m i) : ℝ) ≤ smoothR (m i)^z := by
    simpa only [Real.rpow_one, one_mul, Real.norm_eq_abs, Nat.abs_cast,
      abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos (m i)) z)] using hu
  have hh : ((∏ t, lengths t : ℕ) : ℝ) ≤ (2:ℝ)^(auxU k (m i)) := by exact_mod_cast hp
  refine hh.trans ?_
  simpa only [Real.rpow_natCast] using
    Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu'

end Q484.Scales

