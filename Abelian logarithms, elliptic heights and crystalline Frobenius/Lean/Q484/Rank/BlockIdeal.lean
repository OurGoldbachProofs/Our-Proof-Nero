import Q484.Rank.AffineIdeal

namespace Q484.Rank
open MvPolynomial Matrix

variable {I J R S K : Type*} [Field K] [Fintype I] [Fintype R]

theorem block_left_kernel (A : Matrix I J K) (B : Matrix R S K) (v : I ⊕ R → K) :
    v ᵥ* fromBlocks A 0 0 B = 0 ↔
      (fun i => v (.inl i)) ᵥ* A = 0 ∧ (fun r => v (.inr r)) ᵥ* B = 0 := by
  simp [funext_iff, Sum.forall, vecMul, dotProduct, Fintype.sum_sum_type]

theorem block_affine_equation (b : I → K) (v : I ⊕ R → K) :
    affineEquation (Sum.elim b 0) v =
      rename Sum.inl (affineEquation b (fun i => v (.inl i))) +
      rename Sum.inr (affineEquation 0 (fun r => v (.inr r))) := by
  simp [affineEquation, Fintype.sum_sum_type]

/-- The right-hand generators can be any generating family of the
homogeneous relation ideal, in particular rational or integral rows. -/
theorem block_ideal (A : Matrix I J K) (B : Matrix R S K) (b : I → K)
    (H : Set (MvPolynomial R K))
    (hH : Ideal.span (affineEquation 0 '' {v | v ᵥ* B = 0}) = Ideal.span H) :
    Ideal.span (affineEquation (Sum.elim b 0) '' {v | v ᵥ* fromBlocks A 0 0 B = 0}) =
      Ideal.span (rename Sum.inl '' (affineEquation b '' {v | v ᵥ* A = 0}) ∪
                  rename Sum.inr '' H) := by
  rw [Ideal.span_union, ← Ideal.map_span, ← Ideal.map_span, ← hH,
    Ideal.map_span, Ideal.map_span, ← Ideal.span_union]
  apply le_antisymm
  · apply Ideal.span_le.mpr
    rintro _ ⟨v, hv, rfl⟩
    obtain ⟨hl, hr⟩ := (block_left_kernel A B v).mp hv
    rw [block_affine_equation]
    exact Ideal.add_mem _ (Ideal.subset_span (Or.inl ⟨_, ⟨_, hl, rfl⟩, rfl⟩))
      (Ideal.subset_span (Or.inr ⟨_, ⟨_, hr, rfl⟩, rfl⟩))
  · apply Ideal.span_mono
    rintro _ (⟨_, ⟨v, hv, rfl⟩, rfl⟩ | ⟨_, ⟨v, hv, rfl⟩, rfl⟩)
    · refine ⟨Sum.elim v 0, (block_left_kernel A B _).mpr ⟨hv, ?_⟩, ?_⟩
      · exact zero_vecMul B
      · rw [block_affine_equation]
        simp [affineEquation]
    · refine ⟨Sum.elim 0 v, (block_left_kernel A B _).mpr ⟨?_, hv⟩, ?_⟩
      · exact zero_vecMul A
      · rw [block_affine_equation]
        simp [affineEquation]

end Q484.Rank
