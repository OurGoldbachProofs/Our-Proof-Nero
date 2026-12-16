import Q484.Corners.Homogenize

namespace Q484.Smooth
open Q484.Compression Q484.Corners
variable {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {d : ℕ}

noncomputable def pattern (c : ↥(allSelections α (β × Fin d))) (r : α × β) :
    Option (Fin d) :=
  (optionSelectionEquiv.symm c r.1).bind fun p => if r.2 = p.1 then some p.2 else none

theorem pattern_prod (c : ↥(allSelections α (β × Fin d))) (z : α × β → Fin d → ℂ) :
    (∏ r, ((pattern c r).map (z r)).getD 1) =
      ∏ i ∈ c.val, z (i.1,i.2.1) i.2.2 := by
  let a := optionSelectionEquiv.symm c
  have he : optionSelection a = c := optionSelectionEquiv.apply_symm_apply c
  have hp := optionSelection_prod a (fun i => z (i.1, i.2.1) i.2.2)
  rw [he] at hp
  rw [hp, Fintype.prod_prod_type]
  refine Finset.prod_congr rfl fun t _ => ?_
  unfold pattern
  change (∏ b : β, (((a t).bind fun p => if b = p.1 then some p.2 else none).map
    (z (t,b))).getD 1) = _
  cases h : a t with
  | none => simp
  | some p =>
    rw [Finset.prod_eq_single p.1]
    · simp
    · intro b _ hb
      simp [hb]
    · simp

end Q484.Smooth
