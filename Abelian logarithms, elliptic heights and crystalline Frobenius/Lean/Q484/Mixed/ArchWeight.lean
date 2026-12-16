import Q484.Local.PlaceProduct

namespace Q484.Mixed
open NumberField

/-- Restrict the embedding to the ground field, then average with the
normalized archimedean weights. The bound is independent of the extension. -/
theorem arch_weight_bound {K : Type*} [Field K] [NumberField K] (a : Kˣ) :
    ∃ C : ℝ, ∀ (F : Type*) [Field F] [NumberField F] [Algebra K F],
      (∑ v : InfinitePlace F, (v.mult : ℝ) / (Module.finrank ℚ F : ℝ) *
        |Real.log (v (algebraMap K F (a : K)))|) ≤ C := by
  classical
  let C : ℝ := ∑ u : InfinitePlace K, |Real.log (u (a : K))|
  refine ⟨C, ?_⟩
  intro F _ _ _
  calc
    _ ≤ ∑ v : InfinitePlace F, (v.mult : ℝ) / (Module.finrank ℚ F : ℝ) * C := by
      apply Finset.sum_le_sum
      intro v _
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      let u := InfinitePlace.mk (v.embedding.comp (algebraMap K F))
      have hu : u (a : K) = v (algebraMap K F (a : K)) := by
        change ‖v.embedding (algebraMap K F (a : K))‖ = _
        rw [InfinitePlace.norm_embedding_eq]
      rw [← hu]
      exact Finset.single_le_sum (f := fun w : InfinitePlace K => |Real.log (w (a : K))|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ u)
    _ = C := by rw [← Finset.sum_mul, Q484.Local.infinite_weight_normalized, one_mul]

end Q484.Mixed
