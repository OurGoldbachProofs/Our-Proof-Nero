import Q484.Smooth.GlobalChange
import Q484.Corners.LabelEquiv

namespace Q484.Smooth
open Q484.Compression Q484.Corners
noncomputable section

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d : ℕ}

def globalFullTransform (M : α → Matrix (Fin d) (Fin d) ℂ)
    (h : (α → Fin d) → ℂ) (g : α → Fin d) : ℂ :=
  ∑ k : α → Fin d, (∏ a, M a (k a) (g a)) * h k

private def pairIndexEquiv :
    ((α → β) × (α → Fin d)) ≃ ↥(fullSelectionIndices α (β × Fin d)) where
  toFun x := fullPair x.1 x.2
  invFun q := (fun a => (fullDirectionChoice q a).1, fun a => (fullDirectionChoice q a).2)
  left_inv := by rintro ⟨f,g⟩; simp [fullPair_choice]
  right_inv := fullPair_eta

set_option maxHeartbeats 2000000 in
theorem globalChange_full_entry (M : α → Matrix (Fin d) (Fin d) ℂ)
    (f t : α → β) (g k : α → Fin d) :
    globalChange (fun r : α × β => M r.1) (fullPair f g).val (fullPair t k).val =
      if t = f then ∏ a, M a (k a) (g a) else 0 := by
  let c := (fullPair t k).val
  let v₀ : ↥c.val → Fin d := fun i => g i.val.1
  have he (v : ↥c.val → Fin d) (h : coordinateSelection c v = (fullPair f g).val) :
      t = f ∧ v = v₀ := by
    have hp (i : ↥c.val) : (f i.val.1, g i.val.1) = (i.val.2.1, v i) := by
      apply (mem_selectionGraph (fun a => (f a, g a)) _ _).mp
      change (i.val.1,i.val.2.1,v i) ∈ (fullPair f g).val.val
      rw [← h]
      unfold coordinateSelection
      exact Finset.mem_map.mpr ⟨i,Finset.mem_univ _,rfl⟩
    constructor
    · funext a
      let i : ↥c.val := ⟨(a,t a,k a), (mem_selectionGraph (fun b => (t b,k b)) a _).mpr rfl⟩
      exact (congrArg Prod.fst (hp i)).symm
    · funext i
      exact (congrArg Prod.snd (hp i)).symm
  rw [globalChange, Matrix.of_apply]
  rw [Finset.sum_eq_single v₀]
  · by_cases htf : t = f
    · have hv : coordinateSelection c v₀ = (fullPair f g).val := by
        apply Subtype.ext
        apply selectionGraph_maximal (fun a => (f a,g a))
          ((mem_allSelections _).mp (coordinateSelection c v₀).property)
        rintro ⟨a,b⟩ hb
        rw [← (mem_selectionGraph _ _ _).mp hb]
        let i : ↥c.val := ⟨(a,t a,k a), (mem_selectionGraph (fun x => (t x,k x)) a _).mpr rfl⟩
        unfold coordinateSelection
        refine Finset.mem_map.mpr ⟨i, Finset.mem_univ _, ?_⟩
        change (a,t a,g a) = (a,f a,g a)
        rw [htf]
      rw [if_pos hv, if_pos htf]
      change (∏ i : ↥c.val, M i.val.1 i.val.2.2 (g i.val.1)) = _
      refine Eq.trans (Finset.prod_attach c.val (fun i => M i.1 i.2.2 (g i.1))) ?_
      change (∏ i ∈ selectionGraph (fun a => (t a,k a)), M i.1 i.2.2 (g i.1)) = _
      rw [selectionGraph, Finset.prod_map]
      rfl
    · rw [if_neg (show coordinateSelection c v₀ ≠ (fullPair f g).val from
        fun h => htf (he v₀ h).1), if_neg htf]
  · exact fun v _ hv => if_neg (fun h => hv (he v h).2)
  · simp

set_option maxHeartbeats 2500000 in
theorem globalChange_full (β : Type) [Fintype β] [DecidableEq β]
    (M : α → Matrix (Fin d) (Fin d) ℂ) (h : (α → Fin d) → ℂ) :
    (globalChange (fun r : α × β => M r.1)).submatrix
      (fun i : ↥(fullSelectionIndices α (β × Fin d)) => i.val)
      (fun j : ↥(fullSelectionIndices α (β × Fin d)) => j.val) *
      fullDirectionMatrix β h = fullDirectionMatrix β (globalFullTransform M h) := by
  classical
  ext b u : 1
  obtain ⟨⟨f,g⟩,rfl⟩ := (pairIndexEquiv (α := α) (β := β) (d := d)).surjective b
  rw [Matrix.mul_apply, ← Equiv.sum_comp (pairIndexEquiv (α := α) (β := β) (d := d)),
    Fintype.sum_prod_type]
  simp only [pairIndexEquiv, Equiv.coe_fn_mk, Matrix.submatrix_apply,
    globalChange_full_entry, fullDirectionMatrix, Matrix.of_apply, fullPair_choice]
  rw [Finset.sum_eq_single f]
  · by_cases hu : u = f <;> simp [hu, globalFullTransform]
  · intro t _ ht
    simp [ht]
  · simp

end
end Q484.Smooth
