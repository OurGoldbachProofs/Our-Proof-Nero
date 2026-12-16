import Q484.Local.EmbeddingWeight
import Q484.Criterion.TraceSelection

namespace Q484.Criterion

open NumberField Module

/-- Cross-multiplied weight identity for the actual good set in
selectTrace. Each infinite place is counted just once. -/
theorem placeTower {F : Type*} [Field F] [NumberField F] [Algebra F ℂ]
    (i : F) (hi : i ^ 2 = -1) (K : Type*) [Field K] [NumberField K]
    [Algebra F K] [FiniteDimensional F K]
    (s : Finset (InfinitePlace K)) (good : InfinitePlace K → Prop)
    [DecidablePred good]
    (hs : ∀ v, v ∈ s.filter good ↔
      ∃ φ : K →ₐ[F] ℂ, InfinitePlace.mk φ.toRingHom = v) :
    (∑ v ∈ s.filter good, (v.mult : ℝ)) * finrank ℚ F = 2 * (finrank ℚ K : ℝ) := by
  classical
  have h := Q484.Local.prolongation_place_weight i hi K
  let g : (K →ₐ[F] ℂ) → InfinitePlace K := fun φ => InfinitePlace.mk φ.toRingHom
  have hs' : s.filter good = Finset.univ.image g := by
    ext v
    simp only [hs v, Finset.mem_image, Finset.mem_univ, true_and, g]
  have hF : (finrank ℚ F : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := F)).ne'
  have hK : (finrank ℚ K : ℝ) ≠ 0 := by exact_mod_cast (finrank_pos (R := ℚ) (M := K)).ne'
  rw [hs', Finset.sum_image (Q484.Local.prolongation_place_injective i hi).injOn]
  rw [← Finset.sum_div] at h
  exact (div_eq_div_iff hK hF).mp h

end Q484.Criterion
