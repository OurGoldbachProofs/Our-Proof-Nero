import Q484.Rank.EmbeddingHull
import Q484.Rank.StructuralBase
import Q484.Rank.StructuralFields

namespace Q484.Rank
open Matrix
noncomputable section
variable {K L F I J S : Type} [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    [Field L] [CharZero L] [Algebra K L] [Field F] [CharZero F] [Algebra F L]
    [Fintype I] [Fintype J] [Fintype S]

theorem rational_of_all_embeddings (Y : Matrix I J F) (T : S → I × J → K)
    (h : ∀ e : K →+* L, ∃ x : S → L, (letI := e.toAlgebra; AlgebraicIndependent K x) ∧
      ∀ i j, algebraMap F L (Y i j) = ∑ s, e (T s (i,j)) * x s) :
    let V := Submodule.span K (Set.range T)
    structuralRank ℚ Y = Y.rank ∧ Y.rank = matrixSpaceRank K V ∧
    ∀ v : I × J → ℚ, v ∈ matrixHull ℚ (fun ij : I × J => Y ij.1 ij.2) ↔
      algebraMap ℚ K ∘ v ∈ V := by
  intro V
  let z := fun ij : I × J => algebraMap F L (Y ij.1 ij.2)
  have hv : ∀ e : K →+* L, (letI := e.toAlgebra; matrixHull K z) = V := by
    intro e
    letI := e.toAlgebra
    obtain ⟨x,hx,he⟩ := h e
    exact matrixHull_eq_span K z x T hx.linearIndependent (fun ij => he ij.1 ij.2)
  have heq := rational_hull_base L Y
  have hr : structuralRank ℚ Y = matrixSpaceRank K V := by
    unfold structuralRank
    rw [← heq, rational_of_embeddingHull z V hv, matrixSpaceRank_extend]
  obtain ⟨x,hx,he⟩ := h (algebraMap K L)
  have hrt : Y.rank = matrixSpaceRank K V := by
    let e := algebraMap K L
    letI := e.toAlgebra
    rw [← rank_base L Y]
    exact (structuralRank_specialization K (Y.map (algebraMap F L)) T x hx he).2
  refine ⟨hr.trans hrt.symm,hrt,fun v => ?_⟩
  rw [← heq]
  exact embeddingHull_mem_iff z V hv v

end
end Q484.Rank

