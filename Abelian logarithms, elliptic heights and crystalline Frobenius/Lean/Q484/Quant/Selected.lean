import Q484.Quant.PowerStop
import Q484.Quant.PowerSampling
import Q484.Quant.SymmetricRank
import Q484.Quant.StageMonotone
import Q484.Quant.StageRows
import Q484.Quant.StageRank
import Q484.Quant.MovingStage
import Q484.Quant.Reduction

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Filter
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] {d u : ℕ} {E : ℝ} {z : ι → K}

set_option maxHeartbeats 1400000 in
set_option maxRecDepth 4096 in
theorem QuantitativeInput.selected (x : QuantitativeInput d u E z)
    (hd : 0 < d) (hu : 0 < u) (hu' : u = stoppingDimension (Fintype.card ι) d)
    {A : ℝ} (hA : 1 ≤ A) {τ : ℂ} (ht : τ ≠ 0) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    (p b : ℕ) (hp : p.Prime) (hb : 1 ≤ b)
    (hf : Fintype.card (Fin (Fintype.card ι * d) → Letter ι) ≤ b)
    {C : ℝ} (hc : 0 < C) (hs : ScaleBound b u C) :
    ∀ᶠ n in atTop, ∃ j < u, ∃ q : ℕ,
      let k := Fintype.card ι * d
      let y := x.powerStage A n
      let Y := y (u-1)
      let F := powerForms k τ U v C Y y j
      let P := primeWindowSet ⌊y j⌋₊
      let e := fun _ : Fin k => (Sum.inl () : Letter ι)
      let W := equationSpace ℂ F
      Module.finrank ℂ W ≤ u-j ∧
      Metric.infDist (sample k τ U v) (W : Set _) ≤ ((2:ℝ)^((naturalLevel C Y j)^5))⁻¹ ∧
      (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2 ^ x.rowBits A 4 n j) ∧
      0 < Module.finrank ℤ (integralSolutions F) ∧
      ConditionedAt e (sample k τ U v) F P p k (naturalLevel C Y j) q ∧
      powerLevel C Y j ≤ (sampledIndex F P q : ℝ) ∧
      (sampledIndex F P q : ℝ) ≤ 2*powerLevel C Y j := by
  let k := Fintype.card ι * d
  let e := fun _ : Fin k => (Sum.inl () : Letter ι)
  have hk : 0 < k := Nat.mul_pos Fintype.card_pos hd
  have he : sample k τ U v e ≠ 0 := by
    change (∏ _ : Fin k, τ) ≠ 0
    simp [ht]
  have hr : Module.finrank ℂ (equationSpace ℂ (symmetryForms (Letter ι) k)) ≤ u := by
    rw [hu']
    exact symmetric_rank ι k
  have hY := x.powerStage_tendsto (zero_lt_one.trans_le hA) (show u-1 < u by omega)
  have h0 := x.powerStage_tendsto (zero_lt_one.trans_le hA) hu
  obtain ⟨a,ha⟩ := eventually_atTop.mp (stage_rank k ht U v)
  obtain ⟨r,hq⟩ := eventually_atTop.mp (power_sampling e (sample k τ U v) he p b k u
    hp hb hk hf hc hs)
  filter_upwards [x.powerStage_monotone hd hu hA,
    hY.eventually (power_stop k ht U v u hr hb hc hs),
    ((naturalLevel_tendsto hc u).comp hY).eventually (eventually_ge_atTop a),
    h0.eventually (eventually_ge_atTop r)] with n hmono hstop hn hlarge
  let y := x.powerStage A n
  let Y := y (u-1)
  obtain ⟨j,hj,hrank,_,_,hclose,hsmall⟩ := hstop y hmono.2.1
  let F := powerForms k τ U v C Y y j
  have hy : 0 ≤ Y := le_trans (by norm_num : (0:ℝ) ≤ 4)
    (hmono.2.2.trans (hmono.2.1 0 hu))
  have hn' : a ≤ naturalLevel C Y j := hn.trans (level_antitone hc hy hj.le)
  obtain ⟨hpos,hbound⟩ := ha _ hn' F hclose
  have hj' : r ≤ y j := hlarge.trans (hmono.1 hu hj (Nat.zero_le j))
  obtain ⟨q,hdata⟩ := hq _ hj' Y (hmono.2.1 j hj) j hj F hpos (hbound.trans hf) hsmall
  refine ⟨j,hj,q,hrank,hclose,?_,hpos,hdata⟩
  exact stage_rows (sample k τ U v) y (fun i => stageError 1 (naturalLevel C Y (i+1)) 0)
    hmono.1 (le_refl 4) hj.le

end Q484.Quant
