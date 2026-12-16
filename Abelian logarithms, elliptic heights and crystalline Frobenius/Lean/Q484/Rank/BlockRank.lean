import Q484.Rank.MatrixBaseChange

namespace Q484.Rank
open Matrix Module
variable {I J R S K : Type} [Field K] [Fintype I] [Fintype J] [Fintype R] [Fintype S]

theorem diagonal_block_rank (A : Matrix I J K) (B : Matrix R S K) :
    (Matrix.fromBlocks A 0 0 B).rank = A.rank + B.rank := by
  let f : (LinearMap.range A.mulVecLin × LinearMap.range B.mulVecLin) →ₗ[K] (I ⊕ R → K) :=
    { toFun := fun x => Sum.elim x.1.val x.2.val
      map_add' := by intro x y; funext i; cases i <;> rfl
      map_smul' := by intro a x; funext i; cases i <;> rfl }
  have hi : Function.Injective f := by
    intro x y h
    exact Prod.ext (Subtype.ext (funext fun i => congrFun h (.inl i)))
      (Subtype.ext (funext fun i => congrFun h (.inr i)))
  have he : LinearMap.range (Matrix.fromBlocks A 0 0 B).mulVecLin = LinearMap.range f := by
    apply le_antisymm
    · rintro _ ⟨v, rfl⟩
      refine ⟨(⟨_, LinearMap.mem_range_self A.mulVecLin (v ∘ Sum.inl)⟩,
        ⟨_, LinearMap.mem_range_self B.mulVecLin (v ∘ Sum.inr)⟩), ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add]
      rfl
    · rintro _ ⟨⟨⟨_,x,hx⟩,⟨_,y,hy⟩⟩, rfl⟩
      subst_vars
      refine ⟨Sum.elim x y, ?_⟩
      simp only [Matrix.mulVecLin_apply, Matrix.fromBlocks_mulVec, Matrix.zero_mulVec,
        add_zero, zero_add]
      rfl
  rw [Matrix.rank, he, LinearMap.finrank_range_of_inj hi, Module.finrank_prod]
  rfl

theorem block_rank [CharZero K] (A : Matrix I J K) (B : Matrix R S ℚ) :
    (Matrix.fromBlocks A 0 0 (B.map (algebraMap ℚ K))).rank = A.rank + B.rank := by
  rw [diagonal_block_rank, matrix_baseChange]

end Q484.Rank
