import Q484.Compression.Selections
import Q484.Compression.Phase

noncomputable section
namespace Q484.Corners
open Q484.Compression MvPolynomial
variable {α β τ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]

def optionSelection (a : α → Option β) : ↥(allSelections α β) :=
  ⟨Finset.univ.filter (fun p => a p.1 = some p.2), by
    apply (mem_allSelections _).mpr
    intro t b c hb hc
    exact Option.some.inj ((Finset.mem_filter.mp hb).2.symm.trans
      (Finset.mem_filter.mp hc).2)⟩

omit [DecidableEq α] in
@[simp] theorem mem_optionSelection (a : α → Option β) (t : α) (b : β) :
    (t,b) ∈ (optionSelection a).val ↔ a t = some b := by
  simp [optionSelection]

def optionSelectionEquiv : (α → Option β) ≃ ↥(allSelections α β) :=
  Equiv.ofBijective optionSelection (by
    constructor
    · intro a b hab
      funext t
      have h (c : β) : a t = some c ↔ b t = some c := by
        rw [← mem_optionSelection, ← mem_optionSelection, hab]
      cases ha : a t with
      | some c => exact ((h c).mp ha).symm
      | none =>
        cases hb : b t with
        | none => rfl
        | some c =>
          have e := ha.symm.trans ((h c).mpr hb)
          cases e
    · intro s
      have h (t : α) : ∃ o : Option β, ∀ b, o = some b ↔ (t,b) ∈ s.val := by
        by_cases ht : ∃ b, (t,b) ∈ s.val
        · obtain ⟨b,hb⟩ := ht
          refine ⟨some b, fun c => ⟨?_, fun hc => congrArg some
            ((mem_allSelections _).mp s.property t b c hb hc)⟩⟩
          intro he
          exact Option.some.inj he ▸ hb
        · exact ⟨none, fun b => ⟨(fun e => by cases e), fun hb => (ht ⟨b,hb⟩).elim⟩⟩
      choose a ha using h
      refine ⟨a, Subtype.ext ?_⟩
      ext ⟨t,b⟩
      exact (mem_optionSelection a t b).trans (ha t b))

theorem optionSelection_prod (a : α → Option β) (r : α × β → ℂ) :
    (∏ p ∈ (optionSelection a).val, r p) =
      ∏ t, ((a t).map (fun b => r (t,b))).getD 1 := by
  let s := (optionSelection a).val
  let f := fun t => ((a t).map (fun b => r (t,b))).getD 1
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

theorem phase_homogenize (η : ↥(allSelections α β) → MvPolynomial τ ℂ)
    (r : α × β → ℂ) :
    phase (allSelections α β) η r =
      ∑ a : α → Option β, (∏ t, ((a t).map (fun b => r (t,b))).getD 1) •
        η (optionSelection a) := by
  unfold phase
  symm
  apply Fintype.sum_equiv optionSelectionEquiv
  intro a
  change _ = C (∏ p ∈ (optionSelection a).val, r p) * η (optionSelection a)
  rw [optionSelection_prod, Algebra.smul_def]
  rfl

end Q484.Corners

