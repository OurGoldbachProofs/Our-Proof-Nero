import Q484.Spectral.SweepThresholdRates
import Q484.Spectral.SweepChamber

namespace Q484.Spectral
open Filter Real

theorem latticeActualRateBounded (r b q : ℕ) (ε l u : ℝ) (cost : ℕ → ℝ)
    (C : ℝ) (hC : ∀ᶠ R in atTop, cost R ≤ C)
    (hq : 0 < q) (he : 0 ≤ ε) (hl : log (1+3*ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) :
    let N := fun R : ℕ => R^(r+2)
    let rate := fun R : ℕ => sweepCommonRate (u*q-(1-u)*b)
      ((2 : ℝ)^(-l)*(1+3*ε)) (cost R) R
    Tendsto rate atTop atTop ∧ (∀ᶠ R in atTop, 0 < rate R * N R) ∧
    Tendsto (fun R => (log (2 + ((b * (R * N R) : ℕ) : ℝ)) / log 2) / N R)
      atTop (nhds 0) := by
  intro N rate
  obtain ⟨_, _, ht, _, _, hd⟩ := sweep_threshold_rates r b q ε l u C hq he hl hu
  have hr : Tendsto rate atTop atTop := by
    refine tendsto_atTop.2 fun y => ?_
    filter_upwards [ht.eventually (eventually_ge_atTop y), hC] with R hy hc
    apply hy.trans
    unfold rate sweepCommonRate
    exact min_le_min le_rfl (sub_le_sub_left (div_le_div_of_nonneg_right hc (by norm_num)) _)
  refine ⟨hr, ?_, hd.congr' (Eventually.of_forall fun R => ?_)⟩
  · filter_upwards [hr.eventually (eventually_gt_atTop 0),
      eventually_gt_atTop (0 : ℕ)] with R hrate hR
    exact mul_pos hrate (by unfold N; positivity)
  · simp only [N, Nat.cast_mul, Nat.cast_pow, pow_succ' (R : ℝ) (r+2)]

theorem latticeActualRate {r : ℕ} {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (b q : ℕ) (ε l u : ℝ)
    (hs : ∀ R a, (P R a).sites = (P 0 a).sites)
    (hm : ∀ R a, (P R a).m = (P 0 a).m)
    (hq : 0 < q) (he : 0 ≤ ε) (hl : log (1+3*ε) / log 2 < l)
    (hu : (b : ℝ) / (b + (q : ℝ)) < u) :
    let N := fun R : ℕ => R^(r+2)
    let rate := fun R : ℕ => sweepCommonRate (u*q-(1-u)*b)
      ((2 : ℝ)^(-l)*(1+3*ε)) (∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m) R
    Tendsto rate atTop atTop ∧ (∀ᶠ R in atTop, 0 < rate R * N R) ∧
    Tendsto (fun R => (log (2 + ((b * (R * N R) : ℕ) : ℝ)) / log 2) / N R)
      atTop (nhds 0) := by
  refine latticeActualRateBounded r b q ε l u
    (fun R => ∑ a, ((P R a).sites.card : ℝ) * r * (P R a).m)
    (∑ a, ((P 0 a).sites.card : ℝ) * r * (P 0 a).m) ?_ hq he hl hu
  exact Eventually.of_forall fun R => le_of_eq (Finset.sum_congr rfl fun a _ => by
    rw [hs R a, hm R a])

end Q484.Spectral
