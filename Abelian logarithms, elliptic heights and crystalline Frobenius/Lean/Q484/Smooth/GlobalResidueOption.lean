import Q484.Smooth.GlobalSymbol
import Q484.Stopping.TargetGridLabels

namespace Q484.Smooth
open Q484.Compression Q484.Corners Q484.Stopping
set_option synthInstance.maxSize 4096

variable {α β κ : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {N d : ℕ} [NeZero N]

theorem optionSelection_modprod (a : α → Option β) (r : α × β → ZMod N) :
    (∏ p ∈ (optionSelection a).val, r p) =
      ∏ t, (a t).elim 1 (fun b => r (t,b)) := by
  let s := (optionSelection a).val
  let f := fun t => (a t).elim 1 (fun b => r (t,b))
  calc
    _ = ∏ t ∈ s.image Prod.fst, f t := by
      refine Finset.prod_bij (fun p _ => p.1)
        (fun p hp => Finset.mem_image_of_mem _ hp) ?_ ?_ ?_
      · rintro ⟨t,b⟩ hb ⟨u,c⟩ hc (he : t = u)
        subst u
        exact congrArg (fun x => (t,x))
          ((mem_allSelections _).mp (optionSelection a).property t b c hb hc)
      · intro t ht
        obtain ⟨p,hp,he⟩ := Finset.mem_image.mp ht
        exact ⟨p,hp,he⟩
      · rintro ⟨t,b⟩ hb
        simp [f, (mem_optionSelection a t b).mp hb]
    _ = _ := by
      apply Finset.prod_subset (Finset.subset_univ _)
      intro t _ ht
      cases he : a t with
      | none => simp [f, he]
      | some b => exact (ht (Finset.mem_image.mpr
          ⟨(t,b), (mem_optionSelection a t b).mpr he, rfl⟩)).elim

theorem globalResidueOption (l : ↥(allSelections α (β × Fin d)) → ZMod N)
    (y : α × β → Fin d → ZMod N) :
    globalResidue l y = ∑ a : α → Option (β × Fin d),
      (∏ t, (a t).elim 1 (fun p => y (t,p.1) p.2)) * l (optionSelection a) := by
  symm
  apply Fintype.sum_equiv optionSelectionEquiv
  intro a
  exact congrArg (fun z => z * l (optionSelection a))
    (optionSelection_modprod a (fun p => y (p.1,p.2.1) p.2.2)).symm

theorem optionSelection_fullPair (p : α → β × Fin d) :
    optionSelection (fun i => some (p i)) =
      (fullPair (fun i => (p i).1) (fun i => (p i).2)).val := by
  apply Subtype.ext
  ext ⟨i,b⟩
  change (i,b) ∈ (optionSelection (fun i => some (p i))).val ↔ (i,b) ∈ selectionGraph p
  simp [eq_comm]

theorem optionSelection_proper (a : α → Option (β × Fin d))
    (ha : ¬ ∀ i, ∃ p, a i = some p) :
    optionSelection a ∈ (fullSelectionIndices α (β × Fin d))ᶜ := by
  apply Finset.mem_compl.mpr
  intro h
  apply ha
  intro i
  obtain ⟨p,hp⟩ := ((mem_fullSelections_iff _).mp ((mem_fullSelectionIndices _).mp h)).2 i
  exact ⟨p,(mem_optionSelection a i p).mp hp⟩

theorem optionSelection_label (e : (α → Fin d) ≃ κ) (S : AddSubgroup (κ → ZMod N))
    (l : Subtype (allowedLabels β (↑(S.map (targetEquiv N e).toAddMonoidHom) : Set ((α → Fin d) → ZMod N))))
    (a : α → Option (β × Fin d)) (ha : ¬ ∀ i, ∃ p, a i = some p) :
    l.val (optionSelection a) =
      (targetGridLabels e S β l).2 ⟨optionSelection a, optionSelection_proper a ha⟩ :=
  rfl

end Q484.Smooth
