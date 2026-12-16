import Q484.Tensor.CoordinateCards
import Q484.Tensor.Rectangular
import Q484.Tensor.UniformGain

namespace Q484.Tensor
open Q484.Compression Q484.Smooth Q484.Readout Real
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000

theorem coordinate_side_budget {n₀ b d₀ : ℕ} (x : Fin n₀ → Fin b → ℤ)
    {β t η : ℝ} (hw : 0 < n₀) (hx : ∀ i, x i ≠ 0)
    (hβ : 1 ≤ β) (ht : 0 ≤ t) (hη : 0 ≤ η) (hd : 0 < d₀)
    (budget : β ^ (η + t * (n₀:ℝ)) * (∏ i, ‖x i‖) ≤ d₀) :
    let q := sideMultiplier (fun j => ‖x j‖) β t η
    (∀ i, 0 < q i) ∧ ((∏ i, q i : ℕ):ℝ) / d₀ ≤ (2:ℝ)^n₀ * exp (-(η/2 * log β)) := by
  intro q
  refine ⟨side_multiplier_pos (fun j => integral_side_norm_ge_one (x j) (hx j)) hβ ht hη, ?_⟩
  apply (div_le_iff₀ (show (0:ℝ) < d₀ by exact_mod_cast hd)).mpr
  refine (integral_side_product_le x hw hx hβ ht hη budget).trans ?_
  rw [Real.rpow_def_of_pos (zero_lt_one.trans_le hβ),
    show log β * (-η / 2) = -(η / 2 * log β) by ring]
  exact le_of_eq (by ring)

theorem coordinate_card_passive {σ W : Type} [Fintype σ] [DecidableEq σ]
    [Fintype W] {N : ℕ} [NeZero N] (full : Finset σ) (k J : ℕ) :
    Fintype.card (JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) =
      (if J = 0 then 0 else (J + (fullᶜ).card - 1).choose (fullᶜ).card) *
        (Fintype.card W * N ^ k) := by
  simpa only [Fintype.card_prod, Fintype.card_fun, Fintype.card_unit, one_pow, one_mul]
    using coordinate_card_Y (N := N) (D := Unit) (W := W) full k J

/-- The actual repeat count from the rectangular tiling, before packing. -/
theorem coordinate_repeat_gain (d₀ Q n w : ℕ) (β η : ℝ)
    (hd : 0 < d₀) (hq : 0 < Q)
    (hb : (Q:ℝ) / d₀ ≤ (2:ℝ)^w * exp (-(η/2 * log β))) :
    (n:ℝ) * (η/2 * log β - w) ≤ log ((tileRows d₀ Q : ℝ)^n) := by
  have hd' : 0 < (d₀:ℝ) := by exact_mod_cast hd
  have hq' : 0 < (Q:ℝ) := by exact_mod_cast hq
  have hceil : ⌈(d₀:ℝ) / Q⌉₊ ≤ tileRows d₀ Q := by
    apply Nat.ceil_le.mpr
    apply (div_le_iff₀ hq').mpr
    exact_mod_cast tileRows_cover d₀ Q hq
  have hp : 0 < (⌈(d₀:ℝ) / Q⌉₊ : ℝ) := lt_of_lt_of_le (by positivity) (Nat.le_ceil _)
  exact (cost_log_repeat hd' hq' w n hb).trans (Real.log_le_log (pow_pos hp _)
    (pow_le_pow_left₀ hp.le (Nat.cast_le.mpr hceil) _))

/-- Applied with either the original or the coset-reindexed active and
passive dimensions. The auxiliary loss must use the chosen passive size. -/
theorem coordinate_gain {σ A Y : Type} [Fintype σ] [DecidableEq σ] [Fintype A] [Fintype Y]
    (full : Finset σ) {n₀ : ℕ} (q : Fin n₀ → ℕ)
    (s U d d₀ : ℕ) (β η : ℝ) (hu : 0 < U) (hd : 0 < d)
    (hd₀ : 0 < d₀) (hq : ∀ i, 0 < q i)
    (hbudget : ((∏ i, q i : ℕ):ℝ) / d₀ ≤ (2:ℝ)^n₀ * exp (-(η/2 * log β))) :
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    0 < Fintype.card A → 0 < Fintype.card I → 0 < Fintype.card Y →
    (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y ≤
      2^s*d*(1+1/(U:ℝ)^200) →
    log d + log (Fintype.card Y) + 1 + 7*log 2 + 600*log U ≤
      (full.card:ℝ)*(η/2 * log β - n₀) →
    7*log 2 + 600*log U ≤ (s:ℝ)*log 2 - log (Fintype.card A) - 2*log (Fintype.card Y) := by
  intro I ha hi hy hv haux
  have hr : (full.card:ℝ)*(η/2 * log β - n₀) ≤ log (Fintype.card I) := by
    unfold I
    rw [coordinate_card_I, Nat.cast_pow]
    exact coordinate_repeat_gain _ _ _ _ β η hd₀ (Finset.prod_pos fun i _ => hq i) hbudget
  exact uniform_gain _ _ _ s U d hu hd ha hi hy hv (haux.trans hr)

/-- The factor D indexes cosets. Moving it into A preserves the state
volume and removes it from the twice-charged passive dimension. -/
theorem coordinate_gain_repacked {σ D W : Type} [Fintype σ] [DecidableEq σ]
    [Fintype D] [Fintype W] {n₀ N : ℕ} [NeZero N] (full : Finset σ)
    (q : Fin n₀ → ℕ) [∀ i, NeZero (N * q i)] (J k s U d d₀ : ℕ) (β η : ℝ)
    (hu : 0 < U) (hd : 0 < d) (hd₀ : 0 < d₀) (hq : ∀ i, 0 < q i)
    (hbudget : ((∏ i, q i : ℕ):ℝ) / d₀ ≤ (2:ℝ)^n₀ * exp (-(η/2 * log β))) :
    let A := ↥full → AddChar (faceBox (fun i => N * q i)) ℂ
    let I := ↥full → Fin (tileRows d₀ (∏ i, q i))
    let Y := JetIndex (fullᶜ).card J × ((↥full → D) × (W × (Fin k → Fin N)))
    let A' := (↥full → D) × A
    let Y' := JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))
    0 < Fintype.card A → 0 < Fintype.card I → 0 < Fintype.card Y →
    (Fintype.card A:ℝ)*Fintype.card I*Fintype.card Y ≤
      2^s*d*(1+1/(U:ℝ)^200) →
    log d + log (Fintype.card Y') + 1 + 7*log 2 + 600*log U ≤
      (full.card:ℝ)*(η/2 * log β - n₀) →
    Fintype.card A' = (Fintype.card D * (N^n₀ * ∏ i, q i))^full.card ∧
    Fintype.card A' * Fintype.card I * Fintype.card Y' =
      Fintype.card A * Fintype.card I * Fintype.card Y ∧
    7*log 2 + 600*log U ≤ (s:ℝ)*log 2 - log (Fintype.card A') - 2*log (Fintype.card Y') := by
  intro A I Y A' Y' ha hi hy hv haux
  have he : Fintype.card A' * Fintype.card I * Fintype.card Y' =
      Fintype.card A * Fintype.card I * Fintype.card Y := by
    unfold A' Y' Y
    simp only [Fintype.card_prod]
    ring
  refine ⟨?_, he, ?_⟩
  · unfold A' A
    rw [Fintype.card_prod, coordinate_card_A, Fintype.card_fun, Fintype.card_coe, ← mul_pow]
  have hpos : 0 < Fintype.card A' * Fintype.card I * Fintype.card Y' := by
    rw [he]
    exact Nat.mul_pos (Nat.mul_pos ha hi) hy
  have hA : 0 < Fintype.card A' := by
    by_contra! h
    simp [show Fintype.card A' = 0 by omega] at hpos
  have hY : 0 < Fintype.card Y' := by
    by_contra! h
    simp [show Fintype.card Y' = 0 by omega] at hpos
  refine coordinate_gain (A := A') (Y := Y') full q s U d d₀ β η hu hd hd₀ hq hbudget
    hA hi hY ?_ haux
  have he' := congrArg (fun n : ℕ => (n:ℝ)) he
  simp only [Nat.cast_mul] at he'
  exact he'.le.trans hv

end Q484.Tensor
