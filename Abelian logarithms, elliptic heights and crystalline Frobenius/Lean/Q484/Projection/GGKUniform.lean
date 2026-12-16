import Q484.AddChange.Canonical

namespace Q484.AddChange

theorem ggk_uniform {T : Type} [Fintype T] (P : T → ℝ → ℝ → Prop)
    (h : ∀ t, ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ P t B D)
    (hm : ∀ t B D B' D', B ≤ B' → D ≤ D' → P t B D → P t B' D') :
    ∃ B D : ℝ, 0 ≤ B ∧ 0 ≤ D ∧ ∀ t, P t B D := by
  classical
  choose B D hB hD hp using h
  refine ⟨∑ t, B t, ∑ t, D t, Finset.sum_nonneg (fun t _ => hB t),
    Finset.sum_nonneg (fun t _ => hD t), fun t => hm t (B t) (D t) _ _ ?_ ?_ (hp t)⟩
  · exact Finset.single_le_sum (f := B) (fun i _ => hB i) (Finset.mem_univ t)
  · exact Finset.single_le_sum (f := D) (fun i _ => hD i) (Finset.mem_univ t)

end Q484.AddChange
