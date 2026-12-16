import Q484.Compression.WeightedScale
import Q484.Compression.WeightedWidth
import Q484.Scales.CoordinateSide
import Q484.Scales.CoordinateInitial

noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

theorem paper_weighted_cost {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {n₀ : ℕ} (hw : 0 < n₀) {η : ℝ} (hη : 0 < η) (C c : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let A := auxU k (m i)
      ∀ (σ Ξ X D₀ κ W : Type) [Fintype σ] [DecidableEq σ]
        (m₀ J d₀ N : ℕ) (full : Finset σ) (q : Fin n₀ → ℕ)
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : WeightedInputs Ξ X D₀ κ W k m₀ J d₀ N full q)
        (l : Ξ) (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a : ℝ) (v : Fin n₀ → ℝ),
        (∀ s r w b, (u.x l s r w b).natAbs ≤ ∏ t, U t) →
        (∀ w b j t, (u.Δ w b j t).natAbs ≤ V j t) →
        N = (m i)^k → q = sideMultiplier v (D i) (a*k) η →
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * R^C) →
        (Fintype.card (Fin k → κ) : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ v t) →
        full.card ≤ A → 1 + n₀ ≤ A^500 →
        R^8 ≤ (tileRows d₀ (∏ j, q j) : ℝ) →
        let Y' := (((JetIndex (fullᶜ).card J × (W × (Fin k → Fin N))) ×
          ((↥full → AddChar (faceBox (fun j => N * q j)) ℂ) × (↥full → D₀))) ×
          (↥full → Fin (tileRows d₀ (∏ j, q j))))
        Fintype.card Y' ≤ 2 * Fintype.card X →
          u.cost l ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊ := by
  filter_upwards [h.coordinate_side k hw hη C c, h.coordinate_charge_scale k]
    with i hside hsize
  intro R A σ Ξ X D₀ κ W _ _ m₀ J d₀ N full q _ _ _ _ _ _ _ _ _ _ u l U V a v
    hU hV hN hq hu hb hv hf hd hr Y' hdim
  have hR : 1 ≤ R := by
    unfold R smoothR
    exact Real.one_le_rpow (by norm_num) (sq_nonneg _)
  apply Nat.le_floor
  refine u.cost_scale l U V hU hV R hR (weightedSlots hR hsize hf hd) hr ?_ hdim
  intro j t
  rw [hN, hq]
  exact hside a v U _ (V j) hu hb (hv j) t

end Q484.Compression
