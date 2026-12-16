import Q484.Rank.Lattice

namespace Q484.Rank

open Filter Topology

variable (p : ℕ) [Fact p.Prime] {E : Type*} [AddCommGroup E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [T2Space E]
    [Module ℚ_[p] E] [ContinuousSMul ℚ_[p] E]

/-- In every direction in the span, a closed subgroup contains a small ball
on that line. This avoids choosing a basis within the subgroup. -/
theorem eventually_smul_mem_padic (H : AddSubgroup E) (hH : IsClosed (H : Set E))
    {x : E} (hx : x ∈ Submodule.span ℚ_[p] (H : Set E)) :
    ∀ᶠ t : ℚ_[p] in 𝓝 0, t • x ∈ H := by
  induction hx using Submodule.span_induction with
  | mem x hx =>
    have h : Set.range (fun n : ℤ => (n : ℤ_[p])) ⊆
        (fun b : ℤ_[p] => (b : ℚ_[p]) • x) ⁻¹' (H : Set E) := by
      rintro _ ⟨n, rfl⟩
      change ((n : ℤ_[p]) : ℚ_[p]) • x ∈ H
      simpa only [PadicInt.coe_intCast, Int.cast_smul_eq_zsmul] using H.zsmul_mem hx n
    have hc : Continuous (fun b : ℤ_[p] => (b : ℚ_[p]) • x) :=
      continuous_subtype_val.smul continuous_const
    filter_upwards [Metric.ball_mem_nhds (0 : ℚ_[p]) zero_lt_one] with t ht
    rw [Metric.mem_ball, dist_zero_right] at ht
    exact closure_minimal h (hH.preimage hc)
      (PadicInt.denseRange_intCast (p := p) (⟨t, ht.le⟩ : ℤ_[p]))
  | zero =>
    exact Eventually.of_forall fun t => by rw [smul_zero]; exact H.zero_mem
  | add x y _ _ ihx ihy =>
    filter_upwards [ihx, ihy] with t htx hty
    rw [smul_add]
    exact H.add_mem htx hty
  | smul a x _ ih =>
    have h : Tendsto (fun t : ℚ_[p] => t * a) (𝓝 0) (𝓝 0) := by
      have hc : Continuous (fun t : ℚ_[p] => t * a) :=
        continuous_id.mul continuous_const
      simpa only [zero_mul] using hc.tendsto 0
    filter_upwards [h.eventually ih] with t ht
    rw [← mul_smul]
    exact ht

/-- §11, line 4156. In the induced topology the closed additive subgroup is
open in its own rational p-adic span. -/
theorem open_in_padic_span [FiniteDimensional ℚ_[p] E]
    (H : AddSubgroup E) (hH : IsClosed (H : Set E)) :
    IsOpen {x : Submodule.span ℚ_[p] (H : Set E) | (x : E) ∈ H} := by
  classical
  let V := Submodule.span ℚ_[p] (H : Set E)
  let b := Module.finBasis ℚ_[p] V
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change (x : E) ∈ H at hx
  have hcoord (i : Fin (Module.finrank ℚ_[p] V)) :
      ∀ᶠ y : V in 𝓝 x, b.coord i (y - x) • (b i : E) ∈ H := by
    have h : Tendsto (fun y : V => b.coord i (y - x)) (𝓝 x) (𝓝 0) := by
      have hc : Continuous (fun y : V => b.coord i (y - x)) :=
        (b.coord i).continuous_of_finiteDimensional.comp
          (continuous_id.sub continuous_const)
      simpa using hc.tendsto x
    exact h.eventually (eventually_smul_mem_padic p H hH (b i).property)
  filter_upwards [eventually_all.mpr hcoord] with y hy
  have hs : (↑(y - x) : E) ∈ H := by
    have he : (∑ i, b.coord i (y - x) • (b i : E)) = (↑(y - x) : E) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply, Module.Basis.coord_apply]
        using congrArg V.subtype (b.sum_repr (y - x))
    rw [← he]
    exact H.sum_mem fun i _ => hy i
  change (y : E) ∈ H
  change (y : E) - (x : E) ∈ H at hs
  simpa only [sub_add_cancel] using H.add_mem hs hx

end Q484.Rank
