import Mathlib

namespace Q484.Tubes

/-- On a zero-free chart an order-one lower bound suffices. -/
theorem regular_chart {X : Type*} [TopologicalSpace X] {K : Set (X × ℂ)}
    (hc : IsCompact K) (hne : K.Nonempty)
    (value : X × ℂ → ℝ) (hv : ContinuousOn value K) (hp : ∀ y ∈ K, 0 < value y) :
    ∃ c : ℝ, 0 < c ∧ ∀ x : X, ∃ root : Fin 1 → ℂ, ∀ z : ℂ, (x,z) ∈ K →
      c * (∏ i, ‖z - root i‖) ≤ value (x,z) := by
  obtain ⟨a,ha,hmin⟩ := hc.exists_isMinOn hne hv
  obtain ⟨b,_,hmax⟩ := hc.exists_isMaxOn hne continuous_snd.norm.continuousOn
  have hm := hp a ha
  have hb : 0 < ‖b.2‖ + 1 := by positivity
  refine ⟨value a / (‖b.2‖ + 1), div_pos hm hb, ?_⟩
  intro x
  refine ⟨fun _ => 0, ?_⟩
  intro z hz
  simp only [sub_zero, Finset.prod_const, Finset.card_univ, Fintype.card_fin, pow_one]
  have h : ‖z‖ ≤ ‖b.2‖ := hmax hz
  calc
    _ ≤ value a / (‖b.2‖ + 1) * (‖b.2‖ + 1) :=
      mul_le_mul_of_nonneg_left (by linarith) (div_pos hm hb).le
    _ = value a := div_mul_cancel₀ _ hb.ne'
    _ ≤ _ := hmin hz

end Q484.Tubes
