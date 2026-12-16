import Q484.Curve.UnequalQuotients

namespace Q484.Curve
open Module

/-- All above-mean quotients have the same kernel. The ambient algebra E
need not be a division ring. There is no hypothesis on the rank of points. -/
theorem unequal_common_kernel
    {D E M I : Type*} [DivisionRing D] [Algebra ℚ D] [FiniteDimensional ℚ D]
    [Ring E] [Algebra ℚ E] [AddCommGroup M] [Module ℚ M] [FiniteDimensional ℚ M]
    [Module E M] [Nonempty I]
    {S U : I → Type*} [∀ i, Ring (S i)] [∀ i, Nontrivial (S i)]
    [∀ i, Algebra ℚ (S i)] [∀ i, FiniteDimensional ℚ (S i)]
    [∀ i, AddCommGroup (U i)] [∀ i, Module ℚ (U i)] [∀ i, FiniteDimensional ℚ (U i)]
    (ι : D →ₐ[ℚ] E) (r : ∀ i, E →ₐ[ℚ] S i) (p : ∀ i, M →ₗ[ℚ] U i)
    (hp : ∀ i, Function.Surjective (p i))
    (zero : ∀ i e, r i e = 0 → ∀ x : M, p i (e • x) = 0)
    {g n : ℕ} (hm : finrank ℚ M = 2*g) (a : I → ℕ)
    (hmax : ∀ i, g*n < a i * finrank ℚ D)
    (hcol : ∀ i, a i * finrank ℚ (S i) ≤ finrank ℚ (U i) * n) :
    (∀ x : E, ∃ d : D, ∀ i, r i x = r i (ι d)) ∧
    (∀ i j (x : E), r i x = 0 ↔ r j x = 0) := by
  have iso (i : I) := large_block_identifies_ground ((r i).comp ι) (p i) (hp i)
    hm (hmax i) (hcol i)
  have one (i : I) (e : E) (he : r i e = 1) (x : M) : p i (e • x) = p i x := by
    have h := zero i (e-1) (by rw [map_sub,he,map_one,sub_self]) x
    rwa [sub_smul,one_smul,map_sub,sub_eq_zero] at h
  have common (x : E) : ∃ d : D, ∀ i, r i x = r i (ι d) := by
    obtain ⟨j⟩ := ‹Nonempty I›
    obtain ⟨d,hd⟩ := (iso j).1.2 (r j x)
    refine ⟨d, fun i => ?_⟩
    obtain ⟨b,hb⟩ := (iso i).1.2 (r i x)
    have he := large_blocks_common_coefficient ι (r j) (r i) (p j) (p i)
      (hp j) (hp i) (zero j) (one i) hm (iso j).2 (iso i).2 x d b hd.symm hb.symm
    rw [he]
    exact hb.symm
  refine ⟨common, ?_⟩
  intro i j x
  obtain ⟨d,hd⟩ := common x
  have iffzero (k : I) : r k x = 0 ↔ d = 0 := by
    rw [hd]
    change ((r k).comp ι) d = 0 ↔ d = 0
    rw [← map_zero ((r k).comp ι), (iso k).1.1.eq_iff]
  exact (iffzero i).trans (iffzero j).symm

end Q484.Curve
