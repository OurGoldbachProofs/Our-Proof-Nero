import Q484.Curve.AnalyticStack

namespace Q484.Curve
open Filter Topology

theorem exact_integral_coeff_iff {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (V : Submodule K E) (c : ℕ → E) (n : ℕ) :
    ExactIntegralOrder V c n ↔ (∀ i < n, c i ∈ V) ∧ c n ∉ V := by
  refine ⟨fun h => ?_,fun h => annihilator_ideal_order ((annihilator_order_iff V c n).mpr h)⟩
  have lo (i) (hi : i < n) : c i ∈ V := by
    apply (detected_by_annihilators V _).mp
    intro l hl
    have hm : PowerSeries.mk (fun j => l (c j)) ∈ annihilatorIdeal V c := by
      apply Ideal.subset_span
      exact ⟨l,hl,fun j => by rw [PowerSeries.coeff_mk]⟩
    simpa only [PowerSeries.coeff_mk] using h.1 hm i hi
  refine ⟨lo,fun hn => h.2 (Ideal.span_le.mpr ?_)⟩
  rintro f ⟨l,hl,hf⟩ i hi
  rw [hf]
  apply (detected_by_annihilators V _).mpr _ l hl
  rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|hlt
  · exact hn
  · exact lo _ hlt

variable {L E : Type*} [NontriviallyNormedField L] [CharZero L] [CompleteSpace L]
  [NormedAddCommGroup E] [NormedSpace L E] [CompleteSpace E]
  (V : Submodule L E) (f : L → E) (u : L → L)
  (hf : AnalyticAt L f 0) (hu : AnalyticAt L u 0)
  (hu0 : u 0 = 0) (hd : deriv u 0 ≠ 0) (h0 : f 0 ∈ V)

theorem localIntegralTaylor_congr {a b : L → E} (he : a =ᶠ[𝓝 0] b) :
    localIntegralTaylor a = localIntegralTaylor b := by
  funext n
  unfold localIntegralTaylor
  rw [he.iteratedDeriv_eq n]

private theorem reparam_first : localIntegralTaylor f 1 = deriv f 0 := by
  simp [localIntegralTaylor,iteratedDeriv_succ]

private theorem reparam_second :
    localIntegralTaylor f 2 ∈ V ↔ deriv (deriv f) 0 ∈ V := by
  rw [← differential_mem_iff V (localIntegralTaylor f) 1]
  have h : differentialCoeffs (localIntegralTaylor f) 1 = deriv (deriv f) 0 := by
    unfold differentialCoeffs localIntegralTaylor
    rw [← Nat.cast_smul_eq_nsmul L,smul_smul]
    norm_num [Nat.factorial,iteratedDeriv_succ]
  rw [h]

include hf hu hu0 in
private theorem reparam_chain :
    deriv (f ∘ u) =ᶠ[𝓝 0] deriv u • (deriv f ∘ u) := by
  have ht : Tendsto u (𝓝 0) (𝓝 0) := by simpa only [hu0] using hu.continuousAt.tendsto
  filter_upwards [ht.eventually hf.eventually_analyticAt,hu.eventually_analyticAt] with z hz hz'
  exact (hz.differentiableAt.hasDerivAt.scomp z hz'.differentiableAt.hasDerivAt).deriv

include hf hu hu0 hd h0 in
theorem integral_reparam_one (h : ExactIntegralOrder V (localIntegralTaylor f) 1) :
    ExactIntegralOrder V (localIntegralTaylor (f ∘ u)) 1 := by
  rw [exact_integral_coeff_iff] at h ⊢
  refine ⟨fun i hi => ?_,fun hm => h.2 ?_⟩
  · have : i = 0 := by omega
    simpa [this,localIntegralTaylor,hu0] using h0
  · rw [reparam_first,(reparam_chain f u hf hu hu0).eq_of_nhds] at hm
    change deriv u 0 • deriv f (u 0) ∈ V at hm
    rw [hu0] at hm
    rw [reparam_first]
    simpa only [inv_smul_smul₀ hd] using V.smul_mem (deriv u 0)⁻¹ hm

include hf hu hu0 hd h0 in
theorem integral_reparam_two (h : ExactIntegralOrder V (localIntegralTaylor f) 2) :
    ExactIntegralOrder V (localIntegralTaylor (f ∘ u)) 2 := by
  rw [exact_integral_coeff_iff] at h ⊢
  have h₁ := h.1 1 (by decide)
  rw [reparam_first] at h₁
  have he := reparam_chain f u hf hu hu0
  constructor
  · intro i hi
    interval_cases i
    · simpa [localIntegralTaylor,hu0] using h0
    · rw [reparam_first,he.eq_of_nhds]
      change deriv u 0 • deriv f (u 0) ∈ V
      rw [hu0]
      exact V.smul_mem _ h₁
  · have ha : AnalyticAt L f (u 0) := by rwa [hu0]
    have hc := ha.deriv.differentiableAt.hasDerivAt.scomp (0 : L)
      hu.differentiableAt.hasDerivAt
    have hh := (hu.deriv.differentiableAt.hasDerivAt.smul hc).congr_of_eventuallyEq he
    intro hm
    rw [reparam_second,hh.deriv,Function.comp_apply,hu0] at hm
    have hv := V.sub_mem hm (V.smul_mem (deriv (deriv u) 0) h₁)
    rw [add_sub_cancel_right,smul_smul] at hv
    apply h.2
    rw [reparam_second]
    simpa only [inv_smul_smul₀ (mul_ne_zero hd hd)] using
      V.smul_mem (deriv u 0 * deriv u 0)⁻¹ hv

include hf hu hu0 hd h0 in
theorem integral_reparam (h : ExactIntegralOrder V (localIntegralTaylor f) 1 ∨
    ExactIntegralOrder V (localIntegralTaylor f) 2) :
    ExactIntegralOrder V (localIntegralTaylor (f ∘ u)) 1 ∨
    ExactIntegralOrder V (localIntegralTaylor (f ∘ u)) 2 :=
  h.imp (integral_reparam_one V f u hf hu hu0 hd h0)
    (integral_reparam_two V f u hf hu hu0 hd h0)

end Q484.Curve
