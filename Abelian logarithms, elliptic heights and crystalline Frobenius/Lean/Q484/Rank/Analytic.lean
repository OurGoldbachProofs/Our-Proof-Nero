import Q484.Rank.Closure
import Q484.Rank.Lattice

namespace Q484.Rank

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [TopologicalSpace V]

/-- §11, lines 4156–4158. The preimage of the closed span contains the closure.
For the reverse inclusion it suffices to take multiples in the open subgroup. -/
theorem log_span_closure_inter_open_of_closed (K : Type*) [Field K] [CharZero K]
    [Module K V] (L : G →+ V) (hL : Continuous L) (Γ U : AddSubgroup G)
    (hU : IsOpen (U : Set G))
    (hc : IsClosed (Submodule.span K (L '' (Γ : Set G)) : Set V)) :
    Submodule.span K (L '' (closure (Γ : Set G) ∩ (U : Set G))) =
      Submodule.span K (L '' (Γ : Set G)) := by
  apply le_antisymm
  · have h : (Γ : Set G) ⊆ L ⁻¹' (Submodule.span K (L '' (Γ : Set G)) : Set V) :=
      fun x hx => Submodule.subset_span ⟨x, hx, rfl⟩
    apply Submodule.span_le.mpr
    rintro _ ⟨x, ⟨hx, _⟩, rfl⟩
    exact closure_minimal h (hc.preimage hL) hx
  · rw [← log_span_inter_of_open K L Γ U hU, ← closure_inter_open_subgroup Γ U hU]
    exact Submodule.span_mono (Set.image_mono subset_closure)

/-- In particular this applies to the Lie algebra over the p-adic field. -/
theorem log_span_closure_inter_open (K : Type*) [NontriviallyNormedField K]
    [CompleteSpace K] [CharZero K] [Module K V] [FiniteDimensional K V]
    [IsTopologicalAddGroup V] [ContinuousSMul K V] [T2Space V]
    (L : G →+ V) (hL : Continuous L) (Γ U : AddSubgroup G) (hU : IsOpen (U : Set G)) :
    Submodule.span K (L '' (closure (Γ : Set G) ∩ (U : Set G))) =
      Submodule.span K (L '' (Γ : Set G)) := by
  exact log_span_closure_inter_open_of_closed K L hL Γ U hU
    (Submodule.span K (L '' (Γ : Set G))).isClosed_of_finiteDimensional

end Q484.Rank
