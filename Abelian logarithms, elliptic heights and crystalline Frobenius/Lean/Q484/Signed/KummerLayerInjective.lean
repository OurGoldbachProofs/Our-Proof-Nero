import Q484.Signed.KummerLayerExact
import Q484.Signed.KummerLayerInfinity

namespace Q484.Signed

variable (p : ℕ) {D : Type*} [Group D] [TopologicalSpace D] [CompactSpace D]
  (tower : ℕ → Subgroup D) (L : Type*) [AddCommGroup L] [DistribMulAction D L]
  [TopologicalSpace L] [DiscreteTopology L] [IsTopologicalAddGroup L] [ContinuousSMul D L]
  (hd : Antitone tower) (hc : ∀ i, IsClosed (tower i : Set D))

include hc in
theorem kummerLayerInfinity_injective :
    Function.Injective (kummerLayerInfinity p tower L hd) := by
  letI := galoisPrimaryAction p L D
  suffices h : ∀ x, kummerLayerInfinity p tower L hd x = 0 → x = 0 by
    intro x y e
    apply sub_eq_zero.mp
    exact h (x-y) (by rw [map_sub,e,sub_self])
  intro x
  obtain ⟨n,u,rfl⟩ := tateInc_cover (kummerLayerUp p tower L hd) x
  induction u using QuotientAddGroup.induction_on with
  | _ c =>
    intro he
    rw [kummerLayerInfinity_inc] at he
    change (QuotientAddGroup.mk (kummerInfinityCochain p tower L n c) :
      kummerInfinityClasses p tower L) = 0 at he
    obtain ⟨y,hy⟩ := (QuotientAddGroup.eq_zero_iff _).mp he
    refine kummerLayerExactAtInfinity p tower L hd hc n c y ?_
    intro g hg
    exact congrArg Subtype.val
      (congrFun hy (⟨g.val,hg⟩ : kummerInfinityGroup tower)).symm

end Q484.Signed
