import Q484.HeightGrid.MarkWord
import Q484.HeightGrid.MarkSum
import Q484.Smooth.GlobalBlocks

namespace Q484.Signed
open Q484.HeightGrid Q484.Smooth MvPolynomial

variable {Λ X F K L I J : Type} [DecidableEq Λ] [Field F] [NumberField F]
    [NormedField K] [Field L]
    {c : I → F} {φ : MvPolynomial (MarkParam I J) F →+* K} {R : MarkParam I J → ℝ}
    {base N factor cut d j : ℕ} {B : ℝ}

theorem cm_mark_global_blocks (M : Λ → Matrix X X K)
    (h : ∀ a, MatrixExpansion c φ R base N factor cut d j B (M a)) :
    MatrixExpansion c φ R base N factor cut d j B (globalBlocks M) := by
  classical
  unfold MatrixExpansion at h
  choose T P H using h
  let s (i k : Λ × X) := if i.1 = k.1 then ({i.1} : Finset Λ) else ∅
  let p (i k : Λ × X) (a : Λ) := P a i.2 k.2
  refine ⟨Σ a, T a, fun i k => MarkSeries.sum (T := T) (s i k) (p i k), ?_, ?_, ?_, ?_, ?_⟩
  · intro i k
    have he : globalBlocks M i k = ∑ a ∈ s i k, M a i.2 k.2 := by
      obtain ⟨a,x⟩ := i
      obtain ⟨b,y⟩ := k
      by_cases e : a = b
      · subst b
        simp [globalBlocks, Matrix.blockDiagonal_apply, s]
      · simp [globalBlocks, Matrix.blockDiagonal_apply, s, e, Ne.symm e]
    rw [he]
    exact MarkSeries.sum_hasSum (T := T) (s i k) (p i k) c φ (fun a => M a i.2 k.2)
      (fun a _ => (H a).1 i.2 k.2)
  · intro i k m
    rw [MarkSeries.sum_layer]
    by_cases e : i.1 = k.1
    · simpa only [s, if_pos e, Finset.sum_singleton, p] using (H i.1).2.1 i.2 k.2 m
    · simp only [s, if_neg e, Finset.sum_empty, map_zero, norm_zero]
      exact (norm_nonneg _).trans ((H i.1).2.1 i.2 k.2 m)
  · intro i k m
    exact MarkSeries.sum_gauss (T := T) (s i k) (p i k) φ R
      (fun a _ => (H a).2.2.1 i.2 k.2 m)
  · intro i k m hm
    exact MarkSeries.sum_degree (T := T) (s i k) (p i k)
      (fun a _ => (H a).2.2.2.1 i.2 k.2 m hm)
  · intro i k
    exact MarkSeries.layerIntegral.sum (T := T) (s i k) (p i k)
      (fun a _ => (H a).2.2.2.2 i.2 k.2)

theorem cm_mark_global_blocks_map (M : Λ → Matrix X X L) (σ : L →+* K)
    (h : ∀ a, MatrixExpansion c φ R base N factor cut d j B ((M a).map σ)) :
    MatrixExpansion c φ R base N factor cut d j B ((globalBlocks M).map σ) := by
  have he : (globalBlocks M).map σ = globalBlocks (fun a => (M a).map σ) := by
    ext ⟨a,x⟩ ⟨b,y⟩ : 1
    by_cases e : a = b
    · subst b
      simp [globalBlocks, Matrix.blockDiagonal_apply]
    · simp [globalBlocks, Matrix.blockDiagonal_apply, e, Ne.symm e]
  rw [he]
  exact cm_mark_global_blocks _ h

end Q484.Signed
