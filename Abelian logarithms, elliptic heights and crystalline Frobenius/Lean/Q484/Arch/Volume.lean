import Q484.Local.ArchTube

namespace Q484.Arch
open MeasureTheory
open scoped ENNReal

/- L866. After local Weierstrass preparation, c is a positive lower
bound for the unit times the frame norm. Roots are listed separately
on each fibre, with multiplicities. No measurable enumeration is used. -/
theorem prepared_fibre_volume {u : ℕ} (root : Fin u → ℂ)
    (s : Set ℂ) {c r η : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hη : η < c * r ^ u)
    (h : ∀ z ∈ s, c * (∏ i, ‖z - root i‖) ≤ η) :
    volume s ≤ (u : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * NNReal.pi) := by
  have sub : s ⊆ ⋃ i, Metric.ball (root i) r := by
    intro z hz
    by_contra hn
    have hd : ∀ i, r ≤ ‖z - root i‖ := by
      intro i
      rw [← dist_eq_norm]
      exact le_of_not_gt fun hi => hn (Set.mem_iUnion.mpr ⟨i, Metric.mem_ball.mpr hi⟩)
    have hp : r ^ u ≤ ∏ i, ‖z - root i‖ := by
      simpa using (Finset.prod_le_prod₀ (s := Finset.univ)
        (fun _ : Fin u => fun _ => hr) (fun i _ => hd i))
    exact (not_le_of_gt hη) ((mul_le_mul_of_nonneg_left hp hc.le).trans (h z hz))
  refine (measure_mono sub).trans ((measure_iUnion_le _).trans ?_)
  simp [tsum_fintype, Complex.volume_ball]

variable {X : Type*} [MeasurableSpace X]

/-- The base measure may already be restricted to a coordinate box.
The radius can be chosen by taking its u-th power equal to 2η/c. -/
theorem prepared_volume (μ : Measure X) {u : ℕ} (s : Set (X × ℂ))
    (hs : MeasurableSet s) {c r η : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hη : η < c * r ^ u)
    (h : ∀ x : X, ∃ root : Fin u → ℂ, ∀ z : ℂ, (x,z) ∈ s →
      c * (∏ i, ‖z - root i‖) ≤ η) :
    (μ.prod volume) s ≤
      (u : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * NNReal.pi) * μ Set.univ := by
  rw [Measure.prod_apply hs, ← lintegral_const]
  apply lintegral_mono
  intro x
  obtain ⟨root, hx⟩ := h x
  exact prepared_fibre_volume root (Prod.mk x ⁻¹' s) hc hr hη hx

/-- The area bound decays with exponent 2/u for a positive order u. -/
theorem prepared_volume_power (μ : Measure X) {u : ℕ} (hu : 0 < u)
    (s : Set (X × ℂ)) (hs : MeasurableSet s) {c η : ℝ} (hc : 0 < c)
    (hη : 0 < η)
    (h : ∀ x : X, ∃ root : Fin u → ℂ, ∀ z : ℂ, (x,z) ∈ s →
      c * (∏ i, ‖z - root i‖) ≤ η) :
    (μ.prod volume) s ≤ (u : ℝ≥0∞) *
      (ENNReal.ofReal ((2 * η / c) ^ (2 / (u : ℝ))) * NNReal.pi) * μ Set.univ := by
  have hx : 0 < 2 * η / c := by positivity
  have hn : (u : ℝ) ≠ 0 := by positivity
  have he : η < c * ((2 * η / c) ^ (1 / (u : ℝ))) ^ u := by
    rw [← Real.rpow_mul_natCast hx.le, div_mul_cancel₀ _ hn, Real.rpow_one,
      mul_div_cancel₀ _ hc.ne']
    linarith
  have hb := prepared_volume μ s hs hc (Real.rpow_nonneg hx.le _) he h
  rw [← ENNReal.ofReal_pow (Real.rpow_nonneg hx.le _),
    ← Real.rpow_mul_natCast hx.le,
    show 1 / (u : ℝ) * ((2 : ℕ) : ℝ) = 2 / (u : ℝ) by push_cast; ring] at hb
  exact hb

/-- Counting the displaced cells in a prepared chart. -/
theorem prepared_tube_count [PseudoMetricSpace X] {I : Type*}
    (μ : Measure X) (cell : I → Set (X × ℂ)) (grid : I → X × ℂ)
    (hm : ∀ i, MeasurableSet (cell i))
    (hd : ∀ i j, i ≠ j → Disjoint (cell i) (cell j))
    (v : ℝ≥0∞) (hv : ∀ i, v ≤ (μ.prod volume) (cell i))
    (f : X × ℂ → ℝ) (hf : Measurable f) (L ρ δ η : ℝ) (hL : 0 ≤ L)
    (hlip : ∀ x y, f x - f y ≤ L * dist x y)
    (hcell : ∀ i x, x ∈ cell i → dist x (grid i) ≤ ρ)
    (s : Finset I) (hs : ∀ i ∈ s, ∃ y, dist (grid i) y ≤ δ ∧ f y ≤ η)
    {u : ℕ} {c r : ℝ} (hc : 0 < c) (hr : 0 ≤ r)
    (hη : η + L * (ρ + δ) < c * r ^ u)
    (h : ∀ x : X, ∃ root : Fin u → ℂ, ∀ z : ℂ,
      f (x,z) ≤ η + L * (ρ + δ) → c * (∏ i, ‖z - root i‖) ≤ f (x,z)) :
    (s.card : ℝ≥0∞) * v ≤
      (u : ℝ≥0∞) * (ENNReal.ofReal r ^ 2 * NNReal.pi) * μ Set.univ := by
  refine (Q484.Local.arch_tube_count (μ.prod volume) cell grid hm hd v hv f
    L ρ δ η hL hlip hcell s hs).trans ?_
  refine prepared_volume μ _ (measurableSet_le hf measurable_const) hc hr hη ?_
  intro x
  obtain ⟨root, hx⟩ := h x
  exact ⟨root, fun z hz => (hx z hz).trans hz⟩

end Q484.Arch
