import Q473Plus.ClosureDifference

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {G T I X : Type*} [Group G] [TopologicalSpace T]
    [Fintype I] [DecidableEq I] [AddCommGroup X] [DistribMulAction G X]

theorem closed_block_index
    (E : LayerCoordinates p I X)
    (b : (I → ℤ_[p]) →+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (ρ : G → T)
    (A : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => A t x)
    (act : ∀ g v, b ((LayerCoordinates.representation G E g).val.transpose.mulVec v) = A (ρ g) (b v))
    (h : ℕ) (L : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) (range : b.range = L)
    (S : Submodule ℤ_[p] (Matrix (Fin n) (Fin n) ℤ_[p]))
    (upper : ∀ g ∈ Subgroup.derivedSeries G h, ∀ x ∈ L,
      ∃ Z ∈ S, ∃ z ∈ L, A (ρ g) x - x - blockLie Z z ∈ matrixImages S L)
    (lower : ∀ Z ∈ S, ∀ z ∈ L, ∃ t ∈ closure (ρ '' (Subgroup.derivedSeries G h : Set G)),
      ∃ x ∈ L, A t x - x = blockLie Z z) :
    actionDifferences (fun g => A (ρ g)) h L = matrixImages S L := by
  apply block_differences _ _ _ _ upper
  · rw [← range]
    exact closed_differences E b _ act h
  · intro Z hZ z hz
    obtain ⟨t,ht,x,hx,e⟩ := lower Z hZ z hz
    rw [← e]
    exact closure_difference ρ A cont h L t ht x hx

end Q473Plus
