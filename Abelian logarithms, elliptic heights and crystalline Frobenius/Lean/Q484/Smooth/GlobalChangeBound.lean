import Q484.Smooth.GlobalChange

namespace Q484.Smooth
open Q484.Compression

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    {d : ℕ}

theorem coordinateSelection_full (c : ↥(allSelections α (β × Fin d))) (v : ↥c.val → Fin d) :
    coordinateSelection c v ∈ fullSelectionIndices α (β × Fin d) ↔
      c ∈ fullSelectionIndices α (β × Fin d) := by
  rw [mem_fullSelectionIndices, mem_fullSelectionIndices, mem_fullSelections_iff,
    mem_fullSelections_iff]
  constructor
  · intro h
    refine ⟨(mem_allSelections _).mp c.property, fun a => ?_⟩
    obtain ⟨b,hb⟩ := h.2 a
    unfold coordinateSelection at hb
    obtain ⟨i,_,hi⟩ := Finset.mem_map.mp hb
    have he : i.val.1 = a := congrArg Prod.fst hi
    subst a
    exact ⟨i.val.2, i.property⟩
  · intro h
    refine ⟨(mem_allSelections _).mp (coordinateSelection c v).property, fun a => ?_⟩
    obtain ⟨b,hb⟩ := h.2 a
    let i : ↥c.val := ⟨(a,b),hb⟩
    refine ⟨(b.1,v i), ?_⟩
    unfold coordinateSelection
    exact Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩

variable (M : α × β → Matrix (Fin d) (Fin d) ℂ)

theorem globalChange_zero (b c : ↥(allSelections α (β × Fin d)))
    (h : ¬ (b ∈ fullSelectionIndices α (β × Fin d) ↔ c ∈ fullSelectionIndices α (β × Fin d))) :
    globalChange M b c = 0 := by
  rw [globalChange, Matrix.of_apply]
  refine Finset.sum_eq_zero fun v _ => if_neg ?_
  intro he
  exact h (he ▸ coordinateSelection_full c v)

theorem globalChange_bound {B : ℝ} (hB : 0 ≤ B) (hM : ∀ r i j, ‖M r i j‖ ≤ B)
    (b c : ↥(allSelections α (β × Fin d))) :
    ‖globalChange M b c‖ ≤ ((d : ℝ) * B + 1)^Fintype.card α := by
  have hc : Fintype.card ↥c.val ≤ Fintype.card α := by
    apply Fintype.card_le_of_injective (fun i : ↥c.val => i.val.1)
    rintro ⟨⟨a,x⟩,hx⟩ ⟨⟨a',y⟩,hy⟩ h
    change a = a' at h
    subst a'
    have he := (mem_allSelections _).mp c.property a x y hx hy
    subst y
    rfl
  rw [globalChange, Matrix.of_apply]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _v : ↥c.val → Fin d, B ^ Fintype.card ↥c.val := by
      refine Finset.sum_le_sum fun v _ => ?_
      split
      · rw [norm_prod]
        exact (Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
          (fun i _ => hM (i.val.1,i.val.2.1) i.val.2.2 (v i))).trans_eq
            (by rw [Finset.prod_const, Finset.card_univ])
      · rw [norm_zero]
        positivity
    _ = ((d : ℝ) * B)^Fintype.card ↥c.val := by
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Fintype.card_fun,
        Fintype.card_fin, Nat.cast_pow, mul_pow]
    _ ≤ _ := (pow_le_pow_left₀ (by positivity : 0 ≤ (d : ℝ) * B)
      (le_add_of_nonneg_right zero_le_one) _).trans
        (pow_le_pow_right₀ (le_add_of_nonneg_left (by positivity)) hc)

end Q484.Smooth
