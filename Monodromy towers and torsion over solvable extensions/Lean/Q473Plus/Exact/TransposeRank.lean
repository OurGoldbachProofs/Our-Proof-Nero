import Q473Plus.Exact.TateReduction
namespace Q473Plus.Exact
open Matrix Module
variable {N K I : Type} [Fintype N] [DecidableEq N] [Field K]
theorem transpose_rank_le (A : I → Matrix N N K) (P Q : Module.End K (N → K))
    (right : ∀ i x, P (Matrix.toLin' (A i) x) = P x)
    (fixed : ∀ x, (∀ i, Matrix.toLin' (A i)ᵀ x = x) → Q x = x) :
    finrank K (LinearMap.range P) ≤ finrank K (LinearMap.range Q) := by
  let B := LinearMap.toMatrix' P
  have eq : Matrix.toLin' B = P := Matrix.toLin'_toMatrix' _
  have mul (i : I) : B * A i = B := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul,eq]
    exact LinearMap.ext (right i)
  have le : LinearMap.range (Matrix.toLin' Bᵀ) ≤ LinearMap.range Q := by
    rintro _ ⟨x,rfl⟩
    refine ⟨_,fixed _ ?_⟩
    intro i
    change (Matrix.toLin' (A i)ᵀ ∘ₗ Matrix.toLin' Bᵀ) x = _
    rw [← Matrix.toLin'_mul,← Matrix.transpose_mul,mul]
  have h := Submodule.finrank_mono le
  change Bᵀ.rank ≤ _ at h
  rw [Matrix.rank_transpose] at h
  change finrank K (LinearMap.range (Matrix.toLin' B)) ≤ _ at h
  rwa [eq] at h
end Q473Plus.Exact
