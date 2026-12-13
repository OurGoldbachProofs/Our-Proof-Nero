import HistoryInitialSyntax
import HistoryBranches

namespace E949.Restriction.Padding
open E949.Ranked E949.History E949.Syntax949
variable {ι κ : Type} (e : κ ≃ ι) {A B : Set (ι → ℚ)}
    (side : ι → Option Bool) (x y : ι → ℚ)

theorem pull_hull (S : Set (ι → ℚ)) :
    pull e '' dyHull S = dyHull (pull e '' S) := by
  ext z
  constructor
  · rintro ⟨_,⟨n,J,inst,w,v,hw,hv,rfl⟩,rfl⟩
    letI : Fintype J := inst
    exact ⟨n,J,inst,w,fun j => pull e (v j),hw,fun j => ⟨v j,hv j,rfl⟩,rfl⟩
  · rintro ⟨n,J,inst,w,v,hw,hv,rfl⟩
    letI : Fintype J := inst
    choose u hu eq using hv
    refine ⟨_,⟨n,J,inst,w,u,hw,hu,rfl⟩,?_⟩
    have replace : v = fun j => pull e (u j) := funext (fun j => (eq j).symm)
    rw [replace]
    <;> rfl

theorem pull_offsets :
    pull e '' offsets side B y = offsets (side ∘ e) (pull e '' B) (pull e y) := by
  ext z
  constructor
  · rintro ⟨u,⟨vanish,hu⟩,rfl⟩
    exact ⟨fun i hi => vanish (e i) hi,⟨y+u,hu,rfl⟩⟩
  · rintro ⟨zero,⟨v,hv,eq⟩⟩
    refine ⟨pull e.symm z, ⟨?_,?_⟩,?_⟩
    · intro i hi
      apply zero (e.symm i)
      simpa only [Function.comp_apply,e.apply_symm_apply] using hi
    · have same : y + pull e.symm z = v := by
        funext i
        have he := congrFun eq.symm (e.symm i)
        simpa only [Pi.add_apply,pull,e.apply_symm_apply] using he
      rwa [same]
    · funext i
      exact congrArg z (e.symm_apply_apply i)

theorem pull_initial :
    pull e '' initialSpectrum A B x y side =
      initialSpectrum (pull e '' A) (pull e '' B) (pull e x) (pull e y) (side ∘ e) := by
  have hull : pull e '' dyHull (insert x (offsets side B y)) =
      dyHull (insert (pull e x) (offsets (side ∘ e) (pull e '' B) (pull e y))) := by
    rw [pull_hull, Set.image_insert_eq, pull_offsets]
  ext z
  constructor
  · rintro ⟨_,(h|⟨w,hw,rfl|rfl⟩),rfl⟩
    · left
      rw [← Set.image_union]
      exact ⟨_,h,rfl⟩
    · exact Or.inr ⟨pull e w,by rw [← hull]; exact ⟨w,hw,rfl⟩,Or.inl rfl⟩
    · exact Or.inr ⟨pull e w,by rw [← hull]; exact ⟨w,hw,rfl⟩,Or.inr rfl⟩
  · rintro (h|⟨w,hw,eq⟩)
    · rw [← Set.image_union] at h
      obtain ⟨v,hv,rfl⟩ := h
      exact ⟨v,Or.inl hv,rfl⟩
    · rw [← hull] at hw
      obtain ⟨v,hv,rfl⟩ := hw
      rcases eq with rfl | rfl
      · exact ⟨y+v,Or.inr ⟨v,hv,Or.inl rfl⟩,rfl⟩
      · exact ⟨-(y+v),Or.inr ⟨v,hv,Or.inr rfl⟩,rfl⟩

variable {α : Type} [LinearOrder α] [OrderBot α] {X Y : Frame α}
    {l r : X.coord → Y.coord}
    {left right : (X.coord → ℚ) → (Y.coord → ℚ)}

theorem initial_syntax (syn : HasSyntax X)
    (hl : Relabels l left) (hr : Relabels r right)
    (s : Y.coord → Option Bool) (p q : Y.coord → ℚ) :
    HasSyntax (replaceSpectrum Y
      (initialSpectrum (left '' X.spectrum) (right '' X.spectrum) p q s)) := by
  let a := (Fintype.equivFin Y.coord).symm
  refine ⟨_,a,?_⟩
  change Generated (pull a '' initialSpectrum (left '' X.spectrum) (right '' X.spectrum) p q s)
  rw [pull_initial]
  exact generated_initial _ _ _ (syn.linear_image (Y := Y) hl.linear a)
    (syn.linear_image (Y := Y) hr.linear a)

#print axioms initial_syntax
end E949.Restriction.Padding
