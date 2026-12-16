import Q484.Height.MarkInverse

namespace Q484.Height
open Q484.Crystal Matrix

variable {I J K : Type*} [NormedField K]

private theorem markEntryBound (n d y v : K) {B V : ℝ}
    (hy : ‖y‖ ≤ B) (hv : ‖v‖ ≤ V) :
    ‖(-n*y-v)/(n*d)‖ ≤ (‖n‖*B + V)/(‖n‖*‖d‖) := by
  rw [norm_div, norm_mul n d]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine (norm_sub_le _ _).trans (add_le_add ?_ hv)
  rw [norm_mul, norm_neg]
  exact mul_le_mul_of_nonneg_left hy (norm_nonneg _)

theorem markSolveU_bound (n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (m : MarkIndex I J → K) {A M V : ℝ}
    (hA : 0 ≤ A) (hU : ∀ a b, ‖U a b‖ ≤ A)
    (hm : ∀ t, ‖m t‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ V) (i : I) :
    ‖markSolveU n U v m i‖ ≤ (‖n‖*(2*A*M) + V)/(‖n‖*‖U.det‖) := by
  have hy (a : Fin 2) :
      ‖(U *ᵥ (fun b => m (.inl (i,b)))) a‖ ≤ 2*A*M := by
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
    rw [show 2*A*M = A*M + A*M by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;>
      rw [norm_mul] <;> exact mul_le_mul (hU _ _) (hm _) (norm_nonneg _) hA
  have hi := hv i
  rw [Prod.norm_def, max_le_iff] at hi
  rw [Prod.norm_def]
  exact max_le (markEntryBound n U.det _ _ (hy 0) hi.1)
    (markEntryBound n U.det _ _ (hy 1) hi.2)

private theorem markDet_bound (v w : K × K) {V W : ℝ}
    (hv : ‖v‖ ≤ V) (hw : ‖w‖ ≤ W) : ‖markDet v w‖ ≤ 2*V*W := by
  have hV := (norm_nonneg _).trans hv
  rw [Prod.norm_def, max_le_iff] at hv hw
  rw [markDet, show 2*V*W = V*W + V*W by ring]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_mul, norm_mul]
  exact add_le_add (mul_le_mul hv.1 hw.2 (norm_nonneg _) hV)
    (mul_le_mul hv.2 hw.1 (norm_nonneg _) hV)

theorem markSolveC_bound (fst snd : J → I) (e n : K) (U : Matrix (Fin 2) (Fin 2) K)
    (v : I → K × K) (z : J → K) (m : MarkIndex I J → K) {A M V Z : ℝ}
    (hA : 0 ≤ A) (hU : ∀ a b, ‖U a b‖ ≤ A)
    (hm : ∀ t, ‖m t‖ ≤ M) (hv : ∀ i, ‖v i‖ ≤ V) (hz : ∀ j, ‖z j‖ ≤ Z) (j : J) :
    ‖markSolveC fst snd e n U v z m j‖ ≤
      (‖n‖*M + Z + ‖e‖*(2*V*((‖n‖*(2*A*M) + V)/(‖n‖*‖U.det‖))))/‖U.det‖ := by
  rw [markSolveC, norm_div]
  apply div_le_div_of_nonneg_right _ (norm_nonneg _)
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sub_le _ _).trans (add_le_add ?_ (hz j))
    rw [norm_mul, norm_neg]
    exact mul_le_mul_of_nonneg_left (hm _) (norm_nonneg _)
  · rw [norm_mul]
    exact mul_le_mul_of_nonneg_left
      (markDet_bound _ _ (hv _) (markSolveU_bound n U v m hA hU hm hv _)) (norm_nonneg _)

end Q484.Height
