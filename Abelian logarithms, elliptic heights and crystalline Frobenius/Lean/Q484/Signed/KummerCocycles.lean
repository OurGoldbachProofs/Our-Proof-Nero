import Q484.Signed.Restriction

namespace Q484.Signed

variable (G M : Type*) [Group G] [AddCommGroup M] [DistribMulAction G M]
    [TopologicalSpace G] [TopologicalSpace M] [IsTopologicalAddGroup M]

def signedCocycles : AddSubgroup (G → M) where
  carrier := {c | Continuous c ∧ ∀ g h : G, c (g * h) = c g + g • c h}
  zero_mem' := ⟨continuous_const, by intros; simp⟩
  add_mem' := by
    rintro a b ⟨ca, ha⟩ ⟨cb, hb⟩
    refine ⟨ca.add cb, ?_⟩
    intro g h
    simp only [Pi.add_apply, ha, hb, smul_add]
    abel
  neg_mem' := by
    rintro a ⟨ca, ha⟩
    refine ⟨ca.neg, ?_⟩
    intro g h
    simp only [Pi.neg_apply, ha, smul_neg]
    abel

theorem signedCoboundary_le_cocycles [ContinuousSMul G M] :
    (signedCoboundary G M).range ≤ signedCocycles G M := by
  rintro _ ⟨m, rfl⟩
  change Continuous (fun g : G => g • m - m) ∧ _
  refine ⟨(continuous_id.smul continuous_const).sub continuous_const, ?_⟩
  intro g h
  change (g * h) • m - m = g • m - m + g • (h • m - m)
  rw [mul_smul, smul_sub]
  abel

theorem signed_mk_mem_map_iff {G M : Type*} [Group G] [AddCommGroup M]
    [DistribMulAction G M] (H : AddSubgroup (G → M))
    (h : (signedCoboundary G M).range ≤ H) (b : G → M) :
    QuotientAddGroup.mk b ∈ H.map (QuotientAddGroup.mk' (signedCoboundary G M).range) ↔
      b ∈ H := by
  constructor
  · rintro ⟨a, ha, he⟩
    have hd : b - a ∈ (signedCoboundary G M).range := by
      apply (QuotientAddGroup.eq_zero_iff _).mp
      change (QuotientAddGroup.mk' (signedCoboundary G M).range) (b - a) = 0
      rw [map_sub]
      exact sub_eq_zero.mpr he.symm
    simpa only [sub_add_cancel] using H.add_mem (h hd) ha
  · exact fun hb => ⟨b, hb, rfl⟩

end Q484.Signed
