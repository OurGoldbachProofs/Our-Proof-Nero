import Q484.Rank.EffectiveRank
import Q484.Rank.FiniteRankGrid
import Q484.Rank.StructuralAllPlaces

namespace Q484.Rank
open Q484.Geometry Module

variable {s m n : ℕ}

def effectiveSpaceRank (M : Fin s → Matrix (Fin m) (Fin n) ℚ) : ℕ :=
  Finset.univ.sup fun c : Fin s → Fin (min m n + 1) =>
    effectiveRank (∑ i, ((c i).val : ℚ) • M i)

theorem effectiveSpaceRank_eq (M : Fin s → Matrix (Fin m) (Fin n) ℚ) :
    effectiveSpaceRank M = matrixSpaceRank ℚ
      (Submodule.span ℚ (Set.range fun i (z : Fin m × Fin n) => M i z.1 z.2)) := by
  let W := fun i (z : Fin m × Fin n) => M i z.1 z.2
  let V := Submodule.span ℚ (Set.range W)
  have he (a : Fin s → ℚ) :
      (Matrix.of fun i j => (∑ k, a k • W k) (i,j)) = ∑ k, a k • M k := by
    ext i j
    simp [W, Finset.sum_apply, Matrix.sum_apply]
  apply le_antisymm
  · apply Finset.sup_le
    intro c _
    rw [effectiveRank_eq, ← he]
    apply (matrixSpaceRank_le_iff ℚ V _).mp le_rfl
    exact (Submodule.mem_span_range_iff_exists_fun ℚ).mpr ⟨_,rfl⟩
  · apply (matrixSpaceRank_le_iff ℚ V _).mpr
    intro v hv
    obtain ⟨a,rfl⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).mp hv
    rw [he]
    obtain ⟨c,hc⟩ := finiteRankGrid M a
    apply hc.trans
    rw [← effectiveRank_eq]
    exact Finset.le_sup (f := fun c : Fin s → Fin (min m n + 1) =>
      effectiveRank (∑ i, ((c i).val : ℚ) • M i)) (Finset.mem_univ c)

end Q484.Rank
