import Q484.Rank.LogChart

namespace Q484.Rank

variable {G : Type*} [AddCommGroup G] [TopologicalSpace G] [IsTopologicalAddGroup G]
    [CompactSpace G] {V : Type*} [AddCommGroup V] [Module ℚ V]
    [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- Only the values on the open subgroup enter the continuation. -/
theorem globalExpLog (H : AddSubgroup G) (hH : IsOpen (H : Set G)) (t : G → V)
    (hadd : ∀ x ∈ H, ∀ y ∈ H, t (x + y) = t x + t y) (ht : ContinuousAt t 0) :
    ∃ L : G →+ V, Continuous L ∧ ∀ x ∈ H, L x = t x := by
  have hz : t 0 = 0 := by
    have he := hadd 0 H.zero_mem 0 H.zero_mem
    rw [zero_add] at he
    exact add_left_cancel ((add_zero (t 0)).trans he).symm
  let l : H →+ V :=
    { toFun := fun x => t x.val
      map_zero' := hz
      map_add' := fun x y => hadd x x.property y y.property }
  have hl : Continuous l := by
    apply continuous_of_continuousAt_zero l
    have h0 : ContinuousAt t ((0 : H).val) := ht
    exact h0.comp (continuous_subtype_val.continuousAt (x := (0 : H)))
  exact ⟨compactLog H hH l, continuous_compactLog H hH l hl,
    fun x hx => compactLog_apply H hH l ⟨x, hx⟩⟩

end Q484.Rank
