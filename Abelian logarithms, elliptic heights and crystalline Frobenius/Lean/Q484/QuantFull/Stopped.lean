import Q484.QuantFull.Receiver
import Q484.Quant.Selected
import Q484.Quant.SmallField
import Q484.QuantFull.Endpoint

namespace Q484.Quant
open Q484.Main Q484.Stopping Q484.Readout Filter
open scoped Classical

variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]
    [NormedField K] [CharZero K] [IsUltrametricDist K] {r u : ℕ} {E : ℝ} {z : ι → K}

def Stopped (x : QuantitativeInput r u E z) (A C : ℝ) (τ : ℂ) (U : Matrix ι ι ℂ)
    (v : ι → ℂ) (p : ℕ) (stage q m : ℕ → ℕ) : Prop :=
  ∀ᶠ n in atTop,
    let k := Fintype.card ι * r
    let y := x.powerStage A n
    let Y := y (u-1)
    let j := stage n
    let F := powerForms k τ U v C Y y j
    let P := primeWindowSet ⌊y j⌋₊
    let e := fun _ : Fin k => (Sum.inl () : Letter ι)
    let W := equationSpace ℂ F
    j < u ∧ m n = sampledIndex F P (q n) ∧
    Module.finrank ℂ W ≤ u-j ∧
    Metric.infDist (sample k τ U v) (W : Set _) ≤ ((2:ℝ)^((naturalLevel C Y j)^5))⁻¹ ∧
    (∀ f ∈ F, ∀ i, (f i).natAbs ≤ 2 ^ x.rowBits A 4 n j) ∧
    0 < Module.finrank ℤ (integralSolutions F) ∧
    ConditionedAt e (sample k τ U v) F P p k (naturalLevel C Y j) (q n) ∧
    powerLevel C Y j ≤ (m n : ℝ) ∧ (m n : ℝ) ≤ 2*powerLevel C Y j

theorem Stopped.range {x : QuantitativeInput r u E z} {A C : ℝ}
    {τ : ℂ} {U : Matrix ι ι ℂ} {v : ι → ℂ} {p : ℕ} {stage q m : ℕ → ℕ}
    (h : Stopped x A C τ U v p stage q m) :
    ∀ᶠ n in atTop, stage n < u ∧
      powerLevel C (x.powerStage A n (u-1)) (stage n) ≤ (m n : ℝ) ∧
      (m n : ℝ) ≤ 2 * powerLevel C (x.powerStage A n (u-1)) (stage n) := by
  exact h.mono fun _ h => ⟨h.1,h.2.2.2.2.2.2.2⟩

set_option maxHeartbeats 1600000 in
theorem stopped_alternative (z : ι → K) (hz : AlgebraicIndependent ℚ z)
    (p : ℕ) (hp : p.Prime)
    (hnorm : ∀ a : ℤ, ‖(a : K)‖ = (padicNorm p (a : ℚ) : ℝ))
    {d : ℕ} (hr : 2 ≤ r) (hd : 0 < d)
    (he : criticalExponent (Fintype.card ι) (d*r) < E) :
    (ExactHeightMeasure z (d*r) E ∧ IntegralMeasure z (d*r) E ∧ FieldMeasure z r d E) ∨
    ∃ x : QuantitativeInput (d*r) (stoppingDimension (Fintype.card ι) (d*r)) E z,
      x.SmallValue ∧ ∀ (A : ℝ), 1 ≤ A → ∀ (τ : ℂ), τ ≠ 0 →
      ∀ (U : Matrix ι ι ℂ) (v : ι → ℂ) (b : ℕ), 1 ≤ b →
      Fintype.card (Fin (Fintype.card ι * (d*r)) → Letter ι) ≤ b →
      ∃ C : ℝ, 0 < C ∧ ScaleBound b (stoppingDimension (Fintype.card ι) (d*r)) C ∧
      ∃ stage q m : ℕ → ℕ, Stopped x A C τ U v p stage q m := by
  have hr' : 0 < r := by omega
  rcases field_or_small_input z hz p hp hnorm hr' hd he with h | ⟨x,hx⟩
  · have hE : 0 ≤ E := le_trans (by unfold criticalExponent; positivity) he.le
    exact Or.inl ⟨(exactHeightMeasure_iff_integral hE).mpr h.1,h⟩
  right
  refine ⟨x,hx,?_⟩
  intro A hA τ hτ U v b hb hf
  let u₀ := stoppingDimension (Fintype.card ι) (d*r)
  have hu : 0 < u₀ := by
    unfold u₀ stoppingDimension
    apply Nat.choose_pos
    omega
  obtain ⟨C,hC,sc,_⟩ := stage_level b u₀ hb
  have sel := x.selected (Nat.mul_pos hd hr') hu rfl hA hτ U v p b hp hb hf hC sc
  obtain ⟨stage,hstage⟩ := choose_nat_eventually sel
  obtain ⟨q,hq⟩ := choose_nat_eventually (hstage.mono fun _ h => h.2)
  let m := fun n => sampledIndex
    (powerForms (Fintype.card ι * (d*r)) τ U v C (x.powerStage A n (u₀-1))
      (x.powerStage A n) (stage n)) (primeWindowSet ⌊x.powerStage A n (stage n)⌋₊) (q n)
  refine ⟨C,hC,sc,stage,q,m,?_⟩
  unfold Stopped
  filter_upwards [hstage,hq] with n h hn
  exact ⟨h.1,rfl,hn⟩

#print axioms stopped_alternative
end Q484.Quant
