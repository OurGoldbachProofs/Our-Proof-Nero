import Mathlib

namespace Q484.Tensor
open MeasureTheory
noncomputable section

def proj (θ : ℝ) (p : ℝ × ℝ) : ℝ := p.1 * Real.cos θ + p.2 * Real.sin θ

def width (A : Set (ℝ × ℝ)) (θ : ℝ) : ℝ := sSup (proj θ '' A) - sInf (proj θ '' A)

def δ (A : Set (ℝ × ℝ)) : ℝ := (∫ θ in (0 : ℝ)..Real.pi, width A θ) / 2

theorem proj_continuous (p : ℝ × ℝ) : Continuous (fun θ => proj θ p) := by
  unfold proj
  fun_prop

theorem proj_sup_insert (A : Set (ℝ × ℝ)) (hf : A.Finite) (hn : A.Nonempty)
    (p : ℝ × ℝ) (θ : ℝ) :
    sSup (proj θ '' insert p A) = max (proj θ p) (sSup (proj θ '' A)) := by
  rw [Set.image_insert_eq]
  have hb := (hf.image (proj θ)).bddAbove
  have hc := ((hf.image (proj θ)).insert (proj θ p)).bddAbove
  refine le_antisymm (csSup_le (Set.insert_nonempty _ _) ?_)
    (max_le (le_csSup hc (Set.mem_insert _ _))
      (csSup_le (hn.image _) (fun _ hx => le_csSup hc (Set.mem_insert_of_mem _ hx))))
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact le_max_left _ _
  · exact (le_csSup hb hx).trans (le_max_right _ _)

theorem proj_inf_insert (A : Set (ℝ × ℝ)) (hf : A.Finite) (hn : A.Nonempty)
    (p : ℝ × ℝ) (θ : ℝ) :
    sInf (proj θ '' insert p A) = min (proj θ p) (sInf (proj θ '' A)) := by
  rw [Set.image_insert_eq]
  have hb := (hf.image (proj θ)).bddBelow
  have hc := ((hf.image (proj θ)).insert (proj θ p)).bddBelow
  refine le_antisymm (le_min (csInf_le hc (Set.mem_insert _ _))
      (le_csInf (hn.image _) (fun _ hx => csInf_le hc (Set.mem_insert_of_mem _ hx))))
    (le_csInf (Set.insert_nonempty _ _) ?_)
  intro x hx
  rcases Set.mem_insert_iff.mp hx with rfl | hx
  · exact min_le_left _ _
  · exact (min_le_right _ _).trans (csInf_le hb hx)

theorem width_continuous (A : Set (ℝ × ℝ)) (hf : A.Finite) : Continuous (width A) := by
  have h : Continuous (fun θ => sSup (proj θ '' A)) ∧
      Continuous (fun θ => sInf (proj θ '' A)) := by
    induction A, hf using Set.Finite.induction_on with
    | empty => simp only [Set.image_empty]; exact ⟨continuous_const, continuous_const⟩
    | @insert p A _ hf ih =>
      rcases A.eq_empty_or_nonempty with rfl | hn
      · simpa using And.intro (proj_continuous p) (proj_continuous p)
      · simp only [proj_sup_insert A hf hn, proj_inf_insert A hf hn]
        exact ⟨(proj_continuous p).max ih.1, (proj_continuous p).min ih.2⟩
  exact h.1.sub h.2

theorem width_integrable (A : Set (ℝ × ℝ)) (hf : A.Finite) :
    IntervalIntegrable (width A) volume 0 Real.pi :=
  (width_continuous A hf).intervalIntegrable _ _

theorem width_hull_le (A B : Set (ℝ × ℝ)) (hn : A.Nonempty) (hf : B.Finite)
    (h : A ⊆ convexHull ℝ B) (θ : ℝ) : width A θ ≤ width B θ := by
  have hi : convexHull ℝ B ⊆ {p | proj θ p ∈ Set.Icc (sInf (proj θ '' B)) (sSup (proj θ '' B))} := by
    apply convexHull_min
    · intro p hp
      exact ⟨csInf_le (hf.image _).bddBelow (Set.mem_image_of_mem _ hp),
        le_csSup (hf.image _).bddAbove (Set.mem_image_of_mem _ hp)⟩
    · intro p hp q hq a b ha hb hab
      have he : proj θ (a • p + b • q) = a • proj θ p + b • proj θ q := by
        simp [proj, smul_eq_mul]
        <;> ring
      change proj θ (a • p + b • q) ∈ Set.Icc _ _
      rw [he]
      exact convex_Icc _ _ hp hq ha hb hab
  apply sub_le_sub
  · apply csSup_le (hn.image _)
    rintro _ ⟨p,hp,rfl⟩
    exact (hi (h hp)).2
  · apply le_csInf (hn.image _)
    rintro _ ⟨p,hp,rfl⟩
    exact (hi (h hp)).1

theorem δ_hull (A B : Set (ℝ × ℝ)) (hf : A.Finite) (hn : A.Nonempty)
    (hg : B.Finite) (hm : B.Nonempty) (he : convexHull ℝ A = convexHull ℝ B) :
    δ A = δ B := by
  have hw : width A = width B := by
    funext θ
    exact le_antisymm (width_hull_le A B hn hg (by rw [← he]; exact subset_convexHull ℝ A) θ)
      (width_hull_le B A hm hf (by rw [he]; exact subset_convexHull ℝ B) θ)
  unfold δ
  rw [hw]

end
end Q484.Tensor
