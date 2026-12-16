import Q484.Upper.GlobalBaseBounds
import Q484.Compression.BoxPaper
import Q484.Compression.BoxGrowth
import Q484.Scales.LogScale

namespace Q484.Upper
open Q484.Compression Q484.Smooth Q484.Tensor Q484.Readout Q484.Scales Filter
open scoped Classical
set_option synthInstance.maxSize 4096
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

theorem boxScaledBounds {m D : ℕ → ℕ} (h : PaperScale m D) (k : ℕ)
    {n₀ : ℕ} (hw : 0 < n₀) {η : ℝ} (hη : 0 < η) (C c z : ℝ) (hz : 0 ≤ z) :
    ∀ᶠ i in atTop,
      let R := smoothR (m i)
      let A := auxU k (m i)
      ∀ (σ Ξ X D₀ κ W : Type) [Fintype σ] [DecidableEq σ]
        (g m₀ J d₀ N : ℕ) (full : Finset σ) (q : Fin n₀ → ℕ)
        [Fintype X] [DecidableEq X] [Fintype D₀] [DecidableEq D₀]
        [Fintype κ] [DecidableEq κ] [Fintype W] [DecidableEq W] [NeZero N]
        [∀ j, NeZero (N * q j)] (u : BoxInputs Ξ X D₀ κ W g m₀ J d₀ N full q)
        (U : Fin k → ℕ) (V : ↥full → Fin n₀ → ℕ)
        (a : ℝ) {b : ℕ} (v : Fin n₀ → Fin b → ℤ),
        (∀ l s r w e, (u.x l s r w e).natAbs ≤ ∏ t, U t) →
        (∀ w e j t, (u.Δ w e j t).natAbs ≤ V j t) →
        N = (m i)^k → q = sideMultiplier (fun j => ‖v j‖) (D i) (a*k) η →
        (∀ t, (U t : ℝ) ≤ (m i : ℝ) * (D i : ℝ)^a * R^C) →
        (Fintype.card κ : ℝ) ≤ R^c →
        (∀ j t, (V j t : ℝ) ≤ ‖v t‖) →
        2 ≤ A → full.card ≤ A → 1 + n₀ ≤ A^500 →
        (∀ t, v t ≠ 0) → 0 ≤ a →
        (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
        ∀ P : ℝ, 0 ≤ P →
        (∀ w e j, j ∈ fullᶜ → ‖u.proper w e j‖ ≤ P) →
        (∀ w e p, (u.scalar w e p).re = 0) →
        (Fintype.card D₀ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (Fintype.card W : ℝ) ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ z) →
        (Fintype.card κ : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        ((∏ t, U t : ℕ) : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (N : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        P ≤ (2 : ℝ) ^ (R ^ z) →
        (full.card : ℝ) ≤ (m i : ℝ) * R ^ z →
        ((fullᶜ).card : ℝ) ≤ (2 : ℝ) ^ (R ^ z) →
        (g : ℝ) ≤ R ^ z →
        (J : ℝ) ≤ (m i : ℝ) * R ^ z →
        (∀ ξ L, u.letter ξ = .inl L → ∀ i' j, ‖L i' j‖ ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ z)) →
        (∀ j a i' l, ‖u.M j a i' l‖ ≤ (2 : ℝ) ^ ((m i : ℝ) * R ^ (3*z+1))) ∧
        (∀ l, u.cost l ≤ ⌊(Fintype.card X : ℝ) / R^3⌋₊) := by
  filter_upwards [paper_box_cost h k hw hη C c,
    h.m_top.eventually (eventually_gt_atTop 0),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 8)] with i hcost hm hR
  intro R A σ Ξ X D₀ κ W _ _ g m₀ J d₀ N full q _ _ _ _ _ _ _ _ _ _ u U V a b v
    hU hV hN hq hu hb hv ha hf hd hx ht budget P hP hp hs hD hW hκ hB hN' hP' hf' hg hk hJ hleft
  refine ⟨u.M_growth_aux (m i) z hz hm hR (∏ t, U t) P hP hU hp hs hD hW hκ hB hN'
    hP' hf' hg hk hJ ?_, ?_⟩
  · intro ξ L he i' j
    refine (hleft ξ L he i' j).trans ?_
    apply Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (show 1 ≤ R by change 8 ≤ R at hR; linarith) (by linarith)) (Nat.cast_nonneg _)
  intro l
  exact hcost σ Ξ X D₀ κ W g m₀ J d₀ N full q u l U V a v (hU l) hV hN hq hu hb hv
    ha hf hd hx ht budget

end Q484.Upper

