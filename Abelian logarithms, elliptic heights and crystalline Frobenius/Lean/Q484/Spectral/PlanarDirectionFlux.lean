import Q484.Spectral.PlanarDirection
import Q484.Spectral.PlanarMeasure

namespace Q484.Spectral
open MeasureTheory Q484.Tensor
open scoped Classical

variable {r : ℕ} (x : Fin r → ℝ × ℝ) (s : Finset (Fin r)) (h : s.Nonempty)

theorem directionFluxContinuous (b : Bool) :
    Continuous (fun θ : ℝ => s.sup' h (fun j => direction (b, θ) (x j))) := by
  induction s using Finset.induction_on with
  | empty => simp at h
  | @insert i t _ ih =>
    rcases t.eq_empty_or_nonempty with rfl | ht
    · simpa using direction_continuous b (x i)
    · have he (θ : ℝ) : (insert i t : Finset (Fin r)).sup' h
          (fun j => direction (b,θ) (x j)) =
          max (direction (b,θ) (x i)) (t.sup' ht (fun j => direction (b,θ) (x j))) := by
        refine le_antisymm (Finset.sup'_le _ _ ?_) (max_le
          (Finset.le_sup' (fun j => direction (b,θ) (x j)) (Finset.mem_insert_self i t))
          (Finset.sup'_le _ _ fun j hj =>
            Finset.le_sup' (fun k => direction (b,θ) (x k)) (Finset.mem_insert_of_mem hj)))
        intro j hj
        rcases Finset.mem_insert.mp hj with rfl | hj
        · exact le_max_left _ _
        · exact (Finset.le_sup' (fun k => direction (b,θ) (x k)) hj).trans (le_max_right _ _)
      simp only [he]
      exact (direction_continuous b (x i)).max (ih ht)

theorem directionFluxIntegrable :
    Integrable (fun d => s.sup' h (fun j => direction d (x j))) directionMeasure :=
  directionIntegrable (fun d => s.sup' h (fun j => direction d (x j))) (fun b => (directionFluxContinuous x s h b).continuousOn)

theorem directionFluxWidth (θ : ℝ) :
    s.sup' h (fun j => direction (true,θ) (x j)) +
    s.sup' h (fun j => direction (false,θ) (x j)) = width (s.image x) θ := by
  have hn := (h.image x).to_set.image (proj θ)
  have hf := (s.image x).finite_toSet.image (proj θ)
  have hm (j : Fin r) (hj : j ∈ s) :
      proj θ (x j) ∈ proj θ '' (↑(s.image x) : Set (ℝ × ℝ)) :=
    Set.mem_image_of_mem _ (Finset.mem_image_of_mem x hj)
  simp only [direction_true, direction_false, width, sub_eq_add_neg]
  refine congrArg₂ (· + ·) (le_antisymm (Finset.sup'_le _ _ fun j hj =>
    le_csSup hf.bddAbove (hm j hj)) (csSup_le hn ?_)) (le_antisymm
      (Finset.sup'_le _ _ fun j hj => neg_le_neg (csInf_le hf.bddBelow (hm j hj))) ?_)
  · rintro _ ⟨p, hp, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact Finset.le_sup' (fun k => proj θ (x k)) hj
  · apply neg_le.mp
    apply le_csInf hn
    rintro _ ⟨p, hp, rfl⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hp
    exact neg_le.mp (Finset.le_sup' (fun k => -proj θ (x k)) hj)

theorem directionFluxIntegral :
    (∫ d, s.sup' h (fun j => direction d (x j)) ∂directionMeasure) =
      δ (s.image x) := by
  rw [directionIntegral (fun d => s.sup' h (fun j => direction d (x j))) (fun b => (directionFluxContinuous x s h b).continuousOn)]
  simp only [directionFluxWidth, δ]

end Q484.Spectral

