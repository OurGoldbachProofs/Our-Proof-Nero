import Mathlib

namespace Q484.Rank

variable {T E : Type*} [AddCommGroup T] [TopologicalSpace T]
  [IsTopologicalAddGroup T] [CompactSpace T]
  [AddCommGroup E] [TopologicalSpace E] [T2Space E]

/-- In a compact ambient group, the image of the closed subgroup in an
open chart is closed. This applies to the logarithm on a local abelian variety. -/
theorem closed_image_of_chart (Γ U : AddSubgroup T) (hU : IsOpen (U : Set T))
    (log : T →+ E) (hlog : Continuous log) :
    IsClosed (log '' (closure (Γ : Set T) ∩ (U : Set T))) := by
  have hc : IsClosed (U : Set T) := U.isClosed_of_isOpen hU
  exact ((isClosed_closure.inter hc).isCompact.image hlog).isClosed

theorem closed_chart_subgroup (Γ U : AddSubgroup T) (hU : IsOpen (U : Set T))
    (log : T →+ E) (hlog : Continuous log) :
    ∃ H : AddSubgroup E, IsClosed (H : Set E) ∧
      (H : Set E) = log '' (closure (Γ : Set T) ∩ (U : Set T)) :=
  ⟨(Γ.topologicalClosure ⊓ U).map log, closed_image_of_chart Γ U hU log hlog, rfl⟩

end Q484.Rank
