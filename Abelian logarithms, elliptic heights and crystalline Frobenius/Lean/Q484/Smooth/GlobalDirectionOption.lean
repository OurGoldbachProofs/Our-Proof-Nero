import Q484.Smooth.GlobalSymbol
import Q484.Corners.Homogenize
import Q484.Corners.LabelEquiv

namespace Q484.Smooth
open Q484.Compression Q484.Corners Matrix
noncomputable section
variable {α β σ K : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    [Field K] {d : ℕ} (M : α × β → Matrix (Fin d) (Fin d) ℂ)
    (E : Matrix ↥(allSelections α (β × Fin d)) σ ℂ)

private def optionFactor (t : α) : Option (β × Fin d) → Option (β × Fin d) → ℂ
  | none, none => 1
  | some b, some a => if a.1 = b.1 then M (t,b.1) b.2 a.2 else 0
  | _, _ => 0

def globalDirectionOption (a : α → Option (β × Fin d)) : σ → ℂ :=
  ∑ b : α → Option (β × Fin d), (∏ t, optionFactor M t (b t) (a t)) •
    E (optionSelection b)

private theorem optionFactor_eval (z : α × β → Fin d → ℂ) (t : α)
    (b : Option (β × Fin d)) :
    ((b.map (fun p => (M (t,p.1) *ᵥ z (t,p.1)) p.2)).getD 1) =
      ∑ a : Option (β × Fin d), a.elim 1 (fun p => z (t,p.1) p.2) *
        optionFactor M t b a := by
  cases b with
  | none => simp [Fintype.sum_option, optionFactor]
  | some b =>
    rw [Fintype.sum_option, Fintype.sum_prod_type, Finset.sum_comm]
    simp [optionFactor, mul_ite, ite_mul, Matrix.mulVec, dotProduct, mul_comm]

set_option maxHeartbeats 2000000 in
theorem globalDirection_option (τ : K →+* ℂ)
    (v : ↥(allSelections α (β × Fin d)) → σ → K) (hv : ∀ c j, τ (v c j) = E c j)
    (z : α × β → Fin d → ℂ) :
    globalDirection τ v (fun r => M r *ᵥ z r) =
      ∑ a : α → Option (β × Fin d),
        (∏ t, (a t).elim 1 (fun p => z (t,p.1) p.2)) • globalDirectionOption M E a := by
  unfold globalDirection
  rw [← Equiv.sum_comp (optionSelectionEquiv (α := α) (β := β × Fin d))]
  simp only [globalDirectionOption, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  change (∏ i ∈ (optionSelection b).val,
    (M (i.1,i.2.1) *ᵥ z (i.1,i.2.1)) i.2.2) • (fun j => τ (v (optionSelection b) j)) = _
  rw [optionSelection_prod b (fun i => (M (i.1,i.2.1) *ᵥ z (i.1,i.2.1)) i.2.2)]
  simp only [optionFactor_eval M z, hv]
  rw [Fintype.prod_sum (fun t (a : Option (β × Fin d)) =>
    a.elim 1 (fun p => z (t,p.1) p.2) * optionFactor M t (b t) a), Finset.sum_smul]
  simp only [Finset.prod_mul_distrib]

set_option maxHeartbeats 2000000 in
theorem globalDirectionOption_full (p : α → β × Fin d) :
    globalDirectionOption M E (fun t => some (p t)) =
      ∑ y : α → Fin d, (∏ t, M (t,(p t).1) (y t) (p t).2) •
        E (fullPair (fun t => (p t).1) y).val := by
  let f := fun (y : α → Fin d) (t : α) => some ((p t).1,y t)
  have hf : Function.Injective f := by
    intro y y' h
    exact funext fun t => congrArg Prod.snd (Option.some.inj (congrFun h t))
  unfold globalDirectionOption
  rw [← Finset.sum_subset (f := fun b : α → Option (β × Fin d) =>
    (∏ t, optionFactor M t (b t) (some (p t))) • E (optionSelection b))
    (Finset.subset_univ (Finset.univ.image f)) (by
    intro b _ hb
    suffices (∏ t, optionFactor M t (b t) (some (p t))) = 0 by rw [this, zero_smul]
    by_contra hn
    have he (t : α) : ∃ j, b t = some ((p t).1,j) := by
      have ht : optionFactor M t (b t) (some (p t)) ≠ 0 :=
        fun h => hn (Finset.prod_eq_zero (Finset.mem_univ t) h)
      cases h : b t with
      | none => simp [h, optionFactor] at ht
      | some q =>
        have hp : (p t).1 = q.1 := by
          by_contra hne
          simp [h, optionFactor, hne] at ht
        exact ⟨q.2, by rw [hp]⟩
    choose y hy using he
    exact hb (Finset.mem_image.mpr ⟨y, Finset.mem_univ _, (funext hy).symm⟩)),
    Finset.sum_image hf.injOn]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hs : optionSelection (f y) = (fullPair (fun t => (p t).1) y).val := by
    apply Subtype.ext
    ext ⟨t,q⟩
    rw [mem_optionSelection]
    change some ((p t).1,y t) = some q ↔
      (t,q) ∈ selectionGraph (fun a => ((p a).1,y a))
    rw [mem_selectionGraph, Option.some.injEq]
  rw [hs]
  simp [f, optionFactor]

end
end Q484.Smooth


