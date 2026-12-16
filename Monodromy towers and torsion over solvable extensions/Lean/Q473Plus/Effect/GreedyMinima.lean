import Q473Plus.Effect.MinimaBranch

namespace Q473Plus.Effect.RankTables
variable {r : ℕ} {L V : Type*} [AddCommGroup L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem shortest_outside (j : L →+ V)
    (finite : ∀ C : ℝ, {x : L | ‖j x‖ ≤ C}.Finite)
    (W : Submodule ℝ V) (outside : ∃ x, j x ∉ W) :
    ∃ x, j x ∉ W ∧ ∀ y, j y ∉ W → ‖j x‖ ≤ ‖j y‖ := by
  obtain ⟨x,hx⟩ := outside
  let S := {y : L | ‖j y‖ ≤ ‖j x‖ ∧ j y ∉ W}
  have hf : S.Finite := (finite ‖j x‖).subset fun _ h => h.1
  obtain ⟨z,hz,hm⟩ := Set.exists_min_image S (fun y => ‖j y‖) hf ⟨x,le_rfl,hx⟩
  refine ⟨z,hz.2,fun y hy => ?_⟩
  rcases le_total ‖j y‖ ‖j x‖ with h|h
  · exact hm y ⟨h,hy⟩
  · exact hz.1.trans h

theorem greedy_vectors (j : L →+ V)
    (finite : ∀ C : ℝ, {x : L | ‖j x‖ ≤ C}.Finite)
    (rank : ∀ (u : Fin r → L) (i : Fin r),
      ∃ x, j x ∉ Submodule.span ℝ (j '' (u '' Set.Iio i))) :
    ∃ v : Fin r → L, ∀ i,
      j (v i) ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) ∧
      ∀ x, j x ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) → ‖j (v i)‖ ≤ ‖j x‖ := by
  classical
  suffices step : ∀ n : ℕ, n ≤ r → ∃ v : Fin r → L, ∀ i : Fin r, i.val < n →
      j (v i) ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) ∧
      ∀ x, j x ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)) → ‖j (v i)‖ ≤ ‖j x‖ by
    obtain ⟨v,hv⟩ := step r le_rfl
    exact ⟨v,fun i => hv i i.isLt⟩
  intro n
  induction n with
  | zero => exact fun _ => ⟨fun _ => 0, fun i hi => False.elim (Nat.not_lt_zero _ hi)⟩
  | succ n ih =>
    intro hn
    obtain ⟨v,hv⟩ := ih (by omega)
    let t : Fin r := ⟨n,hn⟩
    obtain ⟨z,hz⟩ := shortest_outside j finite _ (rank v t)
    refine ⟨Function.update v t z,?_⟩
    intro i hi
    have le : i ≤ t := Nat.le_of_lt_succ hi
    have prior : Function.update v t z '' Set.Iio i = v '' Set.Iio i := by
      apply Set.EqOn.image_eq
      intro l hl
      exact Function.update_of_ne (ne_of_lt (lt_of_lt_of_le hl le)) _ _
    rw [prior]
    rcases le.eq_or_lt with h|h
    · subst i
      rw [Function.update_self]
      exact hz
    · rw [Function.update_of_ne h.ne]
      exact hv i h

end Q473Plus.Effect.RankTables
