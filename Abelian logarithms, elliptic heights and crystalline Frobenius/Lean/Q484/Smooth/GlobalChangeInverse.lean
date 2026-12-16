import Q484.Smooth.GlobalChange

namespace Q484.Smooth
open Q484.Compression Matrix
noncomputable section

theorem selection_separate {ι : Type} [DecidableEq ι] (S : Finset (Finset ι))
    (f : ↥S → ℂ)
    (h : ∀ r : ι → ℂ, (∑ b : ↥S, (∏ i ∈ b.val, r i) * f b) = 0)
    (a : ↥S) : f a = 0 := by
  classical
  suffices ∀ n : ℕ, ∀ c : ↥S, c.val.card = n → f c = 0 from this _ a rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro c hc
    have hs := h (fun i => if i ∈ c.val then 1 else 0)
    rw [Finset.sum_eq_single_of_mem c (Finset.mem_univ c)] at hs
    · have ho : (∏ i ∈ c.val, if i ∈ c.val then (1 : ℂ) else 0) = 1 :=
        Finset.prod_eq_one fun i hi => if_pos hi
      rwa [ho, one_mul] at hs
    · intro b _ hbc
      by_cases hb : b.val ⊆ c.val
      · have hlt : b.val.card < c.val.card :=
          Finset.card_lt_card ⟨hb, fun hr => hbc (Subtype.ext (Finset.Subset.antisymm hb hr))⟩
        rw [ih _ (hlt.trans_eq hc) b rfl, mul_zero]
      · obtain ⟨i, hi, hn⟩ := Finset.not_subset.mp hb
        have hz : (∏ j ∈ b.val, if j ∈ c.val then (1 : ℂ) else 0) = 0 :=
          Finset.prod_eq_zero hi (if_neg hn)
        rw [hz, zero_mul]

variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
  {d : ℕ}

set_option maxHeartbeats 1600000 in
theorem globalChange_inverse (M D : α × β → Matrix (Fin d) (Fin d) ℂ)
    (h : ∀ t, D t * M t = 1) : globalChange M * globalChange D = 1 := by
  classical
  ext a c
  apply sub_eq_zero.mp
  refine selection_separate (allSelections α (β × Fin d))
    (fun b => (globalChange M * globalChange D) b c -
      (1 : Matrix ↥(allSelections α (β × Fin d)) ↥(allSelections α (β × Fin d)) ℂ) b c) ?_ a
  intro r
  let v : α × β → Fin d → ℂ := fun t j => r (t.1,t.2,j)
  simp only [mul_sub, Finset.sum_sub_distrib, Matrix.one_apply, mul_ite, mul_zero,
    mul_one, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  apply sub_eq_zero.mpr
  simp only [Matrix.mul_apply, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.sum_mul]
  change (∑ k, (∑ b : ↥(allSelections α (β × Fin d)),
    (∏ i ∈ b.val, v (i.1,i.2.1) i.2.2) * globalChange M b k) * globalChange D k c) = _
  simp only [← globalChange_column M v]
  rw [← globalChange_column D (fun t => M t *ᵥ v t)]
  simp only [Matrix.mulVec_mulVec, h, Matrix.one_mulVec]
  rfl

end
end Q484.Smooth

