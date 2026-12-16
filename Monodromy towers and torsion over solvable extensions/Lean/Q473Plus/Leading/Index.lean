import Q473Plus.Exact.ApproximateSpan
import Q473Plus.DeepBlockError
import Q473Plus.ClosureDifference

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix Exact Exact.Words

variable {p n : ℕ} [Fact p.Prime] {G T I X : Type*} [Group G] [TopologicalSpace T]
    [Fintype I] [DecidableEq I] [AddCommGroup X] [DistribMulAction G X]

theorem leading_block_index
    (E : LayerCoordinates p I X)
    (b : (I → ℤ_[p]) →+ ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (ρ : G → T)
    (A : T → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])) → ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p])))
    (cont : ∀ x, Continuous fun t => A t x)
    (act : ∀ g v, b ((LayerCoordinates.representation G E g).val.transpose.mulVec v) = A (ρ g) (b v))
    (h : ℕ) (L : AddSubgroup ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) (range : b.range = L)
    (t : ℕ) (hn : 3 ≤ n) (hs : 0 < t%n) (deep : ∀ z, p • z ∈ L)
    (upper : ∀ g ∈ Subgroup.derivedSeries G h, ∃ Z ∈ weightSL (p : ℤ_[p]) n t,
      ∀ x, ∃ e, A (ρ g) x - x - blockLie Z x = p^(t/n+3) • e)
    (lower : ∀ Z ∈ weightSL (p : ℤ_[p]) n t,
      ∃ g ∈ closure (ρ '' (Subgroup.derivedSeries G h : Set G)),
      ∀ x, ∃ e, A g x - x - blockLie Z x = p^(t/n+3) • e) :
    actionDifferences (fun g => A (ρ g)) h L = matrixImages (weightSL (p : ℤ_[p]) n t) L := by
  have closed : IsClosed (actionDifferences (fun g => A (ρ g)) h L : Set ((Fin n → ℤ_[p]) × (Fin n → ℤ_[p]))) := by
    rw [← range]
    exact closed_differences E b _ act h
  apply le_antisymm
  · rw [actionDifferences,AddSubgroup.closure_le]
    rintro _ ⟨g,hg,x,hx,rfl⟩
    obtain ⟨Z,hZ,approx⟩ := upper g hg
    obtain ⟨e,he⟩ := approx x
    have mem : blockLie Z x ∈ matrixImages (weightSL (p : ℤ_[p]) n t) L :=
      AddSubgroup.subset_closure ⟨Z,hZ,x,hx,rfl⟩
    change A (ρ g) x - x ∈ matrixImages (weightSL (p : ℤ_[p]) n t) L
    rw [← sub_add_cancel (A (ρ g) x - x) (blockLie Z x)]
    refine AddSubgroup.add_mem _ ?_ mem
    rw [he,show t/n+3=t/n+2+1 by omega,pow_succ',mul_smul]
    exact AddSubgroup.nsmul_mem _ (deep_block_error t hn hs L deep e) p
  unfold matrixImages
  apply approximate_span (p := p) _ closed
  rintro _ ⟨Z,hZ,x,hx,rfl⟩
  obtain ⟨g,hg,approx⟩ := lower Z hZ
  obtain ⟨e,he⟩ := approx x
  have mem : A g x - x ∈ actionDifferences (fun g => A (ρ g)) h L := by
    apply closure_minimal _ closed (closure_difference ρ A cont h L g hg x hx)
    exact AddSubgroup.subset_closure
  refine ⟨_,mem,_,(matrixImages _ L).neg_mem (deep_block_error t hn hs L deep e),?_⟩
  change blockLie Z x - (A g x - x) = _
  rw [smul_neg,← mul_smul,← pow_succ',← he,neg_sub]
end Q473Plus
