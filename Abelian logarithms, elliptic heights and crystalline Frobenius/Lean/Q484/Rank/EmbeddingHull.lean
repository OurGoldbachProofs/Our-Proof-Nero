import Q484.Rank.HullDescent

namespace Q484.Rank

open Submodule

variable {K : Type} [Field K] [CharZero K] {L ι : Type*} [Field L]
    [alg : Algebra K L] [Fintype ι] (Y : ι → L) (V : Submodule K (ι → K))
    (h : ∀ e : K →+* L, (letI := e.toAlgebra; matrixHull K Y) = V)

include alg h in
theorem embeddingHull_stable (σ : K ≃ₐ[ℚ] K) (v : ι → K) (hv : v ∈ V) :
    σ ∘ v ∈ V := by
  let e := algebraMap K L
  rw [← h e]
  change ∀ a : ι → K, (∑ i, e (a i) * Y i) = 0 → ∑ i, a i * σ (v i) = 0
  intro a ha
  rw [← h (e.comp σ.toRingHom)] at hv
  change ∀ b : ι → K, (∑ i, e (σ (b i)) * Y i) = 0 → ∑ i, b i * v i = 0 at hv
  have hz := hv (σ.symm ∘ a) (by simpa only [Function.comp_apply, AlgEquiv.apply_symm_apply] using ha)
  simpa only [map_sum, map_mul, Function.comp_apply, AlgEquiv.apply_symm_apply, map_zero]
    using congrArg σ hz

include alg h in
theorem conjugateSpan_of_embeddingHull : conjugateSpan V = V := by
  refine le_antisymm (span_le.mpr ?_) ?_
  · rintro _ ⟨σ, v, hv, rfl⟩
    exact embeddingHull_stable Y V h σ v hv
  · intro v hv
    exact subset_span ⟨1, v, hv, rfl⟩

include alg h in
theorem rational_of_embeddingHull [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [CharZero L] :
    V = span K ((fun v : ι → ℚ => algebraMap ℚ K ∘ v) '' (matrixHull ℚ Y : Set (ι → ℚ))) := by
  have he : matrixHull K Y = V := h (algebraMap K L)
  exact (conjugateSpan_of_embeddingHull Y V h).symm.trans
    ((congrArg conjugateSpan he.symm).trans (conjugateSpan_matrixHull K Y))

include alg h in
theorem embeddingHull_mem_iff [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K] [CharZero L]
    (v : ι → ℚ) : v ∈ matrixHull ℚ Y ↔ algebraMap ℚ K ∘ v ∈ V := by
  constructor
  · intro hv
    rw [rational_of_embeddingHull Y V h]
    exact subset_span ⟨v, hv, rfl⟩
  · intro hv
    have he : matrixHull K Y = V := h (algebraMap K L)
    rw [← he] at hv
    apply (matrixHull_mem ℚ Y v).mpr
    intro a ha
    have hz := (matrixHull_mem K Y _).mp hv (algebraMap ℚ K ∘ a)
      (by simpa only [Function.comp_apply, ← IsScalarTower.algebraMap_apply ℚ K L] using ha)
    apply (algebraMap ℚ K).injective
    simpa only [map_sum, map_mul, map_zero, Function.comp_apply] using hz

end Q484.Rank
