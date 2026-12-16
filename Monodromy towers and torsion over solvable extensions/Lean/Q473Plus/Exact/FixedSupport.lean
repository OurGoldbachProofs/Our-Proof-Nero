import Q473Plus.Exact.FactorSeparation
open Set
namespace Q473Plus.Exact
variable {F N I K : Type} [Field F] [DecidableEq I]
theorem fixed_separation (v : K → I → N → F)
    (support : ∀ k, ∃ i, ∀ l, l ≠ i → v k l = 0) (k : K) (i : I) :
    isolate i (v k i) ∈ Submodule.span F (range v) := by
  obtain ⟨j,h⟩ := support k
  by_cases hi : i = j
  · subst j
    apply Submodule.subset_span
    refine ⟨k,?_⟩
    funext l
    change v k l = if l = i then v k i else 0
    split
    · subst l; rfl
    · exact h _ ‹_›
  · rw [h i hi,map_zero]
    exact Submodule.zero_mem _
end Q473Plus.Exact
