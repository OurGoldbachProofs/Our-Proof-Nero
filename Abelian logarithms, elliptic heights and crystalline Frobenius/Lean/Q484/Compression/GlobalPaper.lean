import Q484.Compression.GlobalScale
import Q484.Compression.GlobalSize
import Q484.Compression.FineFromRows
import Q484.Compression.WeightedWidth
import Q484.Scales.CoordinateSide
import Q484.Scales.CoordinateInitial
import Q484.Scales.CoordinateRows

noncomputable section
namespace Q484.Compression
open Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2300000
set_option maxRecDepth 4096

theorem paper_global_cost {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {n₀ : ℕ} (hw : 0 < n₀) {η : ℝ} (hη : 0 < η) (C c : ℝ) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let A := auxU k (m i)
      ∀ (σ Ξ X D₀ κ W : Type) [Fintype σ] [DecidableEq σ]
        (g m₀ J d₀ N : ℕ) (full : Finset σ) (q : Fin n₀ → ℕ)
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : GlobalInputs Ξ X D₀ κ W g m₀ J d₀ N full q)
        (l : Ξ) (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a : ℝ) {b : ℕ} (v : Fin n₀ → Fin b → ℤ),
        (∀ s r w e, (u.x l s r w e).natAbs ≤ ∏ t, U t) →
        (∀ w e j t, (u.Δ w e j t).natAbs ≤ V j t) →
        N = (m i)^k → q = sideMultiplier (fun j => ‖v j‖) (D i) (a*k) η →
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * R^C) →
        (Fintype.card κ : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ ‖v t‖) →
        2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
        (∀ t, v t ≠ 0) → 0 ≤ a →
        (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
        u.cost l ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊ := by
  filter_upwards [h.coordinate_side k hw hη C c, h.coordinate_charge_scale k,
    h.coordinate_rows hw hη] with i hside hsize hrows
  intro R A σ Ξ X D₀ κ W _ _ g m₀ J d₀ N full q _ _ _ _ _ _ _ _ _ _ u l U V a b v
    hU hV hN hq hu hb hv ha hf hd hx ht budget
  have hR : 1 ≤ R := by
    unfold R smoothR
    exact Real.one_le_rpow (by norm_num) (sq_nonneg _)
  have hr : R^8 ≤ (tileRows d₀ (∏ j, q j) : ℝ) := by
    rw [hq]
    exact hrows v d₀ (a*k) hx (by positivity) budget
  have hfine := fine_from_rows ha hf hsize hr
  apply Nat.le_floor
  refine u.cost_scale l (∏ t, U t) V hU hV R hR (weightedSlots hR hsize hf hd) hr ?_
    (u.expanded_size A ha (Nat.zero_lt_of_lt hfine) hfine.le)
  intro j t
  rw [hN, hq]
  exact hside a (fun j => ‖v j‖) U _ (V j) hu hb (hv j) t

end Q484.Compression
