import Q473Plus.Exact.SplitColumns
import Q473Plus.Exact.CompactSplit
open Module Set Filter
namespace Q473Plus.Exact
variable {R I V W : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    [AddCommGroup W] [Module R W] [TopologicalSpace I] [TopologicalSpace W]
    [IsTopologicalAddGroup W]

theorem difference_inclusion (H : Set I) (a : ↥H → Module.End R V)
    (b : I → Module.End R W) (j : V →ₗ[R] W)
    (eq : ∀ g x, j (a g x) = b g.val (j x)) :
    (differenceLattice a).map j = differencesOn b (LinearMap.range j) H := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap,differenceLattice,iSup_le_iff]
    rintro g _ ⟨x,rfl⟩
    rw [Submodule.mem_comap,LinearMap.sub_apply,LinearMap.id_apply,map_sub,eq]
    exact (differencesOn_le b _ _ H).mp le_rfl g.val g.property _ (LinearMap.mem_range_self j x)
  · apply (differencesOn_le b _ _ H).mpr
    rintro g hg _ ⟨x,rfl⟩
    refine ⟨a ⟨g,hg⟩ x - x,?_,by rw [map_sub,eq]⟩
    exact (le_iSup (fun i => LinearMap.range (a i - LinearMap.id)) ⟨g,hg⟩)
      (LinearMap.mem_range_self _ x)

theorem difference_closure (H : Set I) (b : I → Module.End R W) (L : Submodule R W)
    (ct : ∀ x, Continuous fun g => b g x)
    (closed : IsClosed (differencesOn b L H : Set W)) :
    differencesOn b L (closure H) = differencesOn b L H := by
  apply le_antisymm
  · refine (differencesOn_le b _ _ _).mpr ?_
    intro g hg x hx
    exact closure_minimal (fun i hi => (differencesOn_le b L _ H).mp le_rfl i hi x hx)
      (closed.preimage ((ct x).sub continuous_const)) hg
  · exact (differencesOn_le b _ _ _).mpr fun i hi =>
      (differencesOn_le b L _ (closure H)).mp le_rfl i (subset_closure hi)

theorem p_adic_difference {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N]
    (H : Set I) (a : ↥H → Module.End ℤ_[p] (N → ℤ_[p]))
    (b : I → Module.End ℤ_[p] (N → ℚ_[p]))
    (eq : ∀ g x, integralInclusion (a g x) = b g.val (integralInclusion x))
    (ct : ∀ x, Continuous fun g => b g x) :
    (differenceLattice a).map integralInclusion =
      differencesOn b (LinearMap.range integralInclusion) (closure H) := by
  have e := difference_inclusion H a b integralInclusion eq
  rw [difference_closure H b _ ct, e]
  rw [← e]
  rw [Submodule.map_coe]
  have ctj : Continuous (integralInclusion (p := p) (ι := N)) := by
    apply continuous_pi
    intro i
    exact continuous_subtype_val.comp (continuous_apply i)
  exact ((Submodule.isCompact_of_fg (IsNoetherian.noetherian _)).image ctj).isClosed
end Q473Plus.Exact
