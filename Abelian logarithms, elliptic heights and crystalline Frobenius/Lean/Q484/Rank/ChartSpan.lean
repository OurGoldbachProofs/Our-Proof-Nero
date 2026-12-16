import Q484.Rank.Analytic

namespace Q484.Rank
open Filter Topology

theorem chartSpan (K : Type*) [NontriviallyNormedField K] [CompleteSpace K] [CharZero K]
    {G T V : Type*} [AddCommGroup G] [AddCommGroup T] [TopologicalSpace T]
    [IsTopologicalAddGroup T] [CompactSpace T] [NormedAddCommGroup V]
    [NormedSpace K V] [FiniteDimensional K V]
    (Γ : AddSubgroup G) (ι : G →+ T) (log : T →+ V) (hlog : Continuous log)
    (U : AddSubgroup T) (hU : IsOpen (U : Set T))
    (S : Submodule K V) (O : Set S) (hO : IsOpen O)
    (e : ↥(closure (Γ.map ι : Set T) ∩ (U : Set T)) ≃ₜ O)
    (he : ∀ x, (e x).val.val = log x.val) :
    S = Submodule.span K (Set.range (fun γ : Γ => log (ι γ.val))) := by
  have him : Set.range (fun γ : Γ => log (ι γ.val)) = log '' (Γ.map ι : Set T) := by
    ext v
    constructor
    · rintro ⟨γ,rfl⟩
      exact ⟨ι γ.val, ⟨γ.val,γ.property,rfl⟩,rfl⟩
    · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
      exact ⟨⟨x,hx⟩,rfl⟩
  rw [him, ← log_span_closure_inter_open K log hlog (Γ.map ι) U hU]
  let Z := closure (Γ.map ι : Set T) ∩ (U : Set T)
  have hz : (0 : T) ∈ Z := ⟨subset_closure (Γ.map ι).zero_mem, U.zero_mem⟩
  have ho : (0 : S) ∈ O := by
    have h : (e ⟨0,hz⟩).val = 0 := Subtype.ext ((he ⟨0,hz⟩).trans (map_zero log))
    exact h ▸ (e ⟨0,hz⟩).property
  apply le_antisymm
  · intro v hv
    let x : S := ⟨v,hv⟩
    have hc : Continuous (fun c : K => c • x) := continuous_id.smul continuous_const
    have ht : Tendsto (fun c : K => c • x) (𝓝[≠] 0) (𝓝 0) := by
      simpa only [zero_smul] using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
    obtain ⟨c,hcO,hc0⟩ := ((ht.eventually (hO.eventually_mem ho)).and
      self_mem_nhdsWithin).exists
    let y : O := ⟨c • x,hcO⟩
    have hm : c • v ∈ Submodule.span K (log '' Z) := by
      refine Submodule.subset_span ⟨(e.symm y).val, (e.symm y).property, ?_⟩
      rw [← he, e.apply_symm_apply]
      rfl
    have hcne : c ≠ 0 := hc0
    simpa only [inv_smul_smul₀ hcne] using (Submodule.span K (log '' Z)).smul_mem c⁻¹ hm
  · apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    exact (he ⟨x,hx⟩) ▸ (e ⟨x,hx⟩).val.property

end Q484.Rank
