import Q473Plus.BlockDifferences
import Q473Plus.ClosedDifferences

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    {V : Type*} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

theorem closure_difference {T : Type*} [TopologicalSpace T]
    (ρ : G → T) (A : T → V → V) (cont : ∀ x, Continuous fun t => A t x)
    (h : ℕ) (L : AddSubgroup V) (t : T)
    (ht : t ∈ closure (ρ '' (Subgroup.derivedSeries G h : Set G))) (x : V) (hx : x ∈ L) :
    A t x - x ∈ closure {v | ∃ g ∈ Subgroup.derivedSeries G h, ∃ y ∈ L, A (ρ g) y - y = v} := by
  have c : Continuous fun s => A s x - x := (cont x).sub continuous_const
  have sub : (fun s => A s x - x) '' (ρ '' (Subgroup.derivedSeries G h : Set G)) ⊆
      {v | ∃ g ∈ Subgroup.derivedSeries G h, ∃ y ∈ L, A (ρ g) y - y = v} := by
    rintro _ ⟨_,⟨g,hg,rfl⟩,rfl⟩
    exact ⟨g,hg,x,hx,rfl⟩
  exact closure_mono sub (image_closure_subset_closure_image c ⟨t,ht,rfl⟩)

end Q473Plus
