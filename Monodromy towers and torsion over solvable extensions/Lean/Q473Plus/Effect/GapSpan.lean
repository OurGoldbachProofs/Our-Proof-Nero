import Q473Plus.Effect.GapQuotient

namespace Q473Plus.Effect.RankTables
variable {R L V : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r k : ℕ}

theorem split_short_span (coord : L ≃+ (Fin r → ℤ))
    (b : Fin k → R) (expansion : ∀ a : R, ∃ c : Fin k → ℤ, a = ∑ i, c i • b i)
    (j : L →+ V) (A : Fin k → V →ₗ[ℝ] V)
    (compat : ∀ i x, j (b i • x) = A i (j x))
    (short : Set L) (inside : ∃ x ∈ short, x ≠ 0)
    (outside : ∃ x, j x ∉ Submodule.span ℝ (j '' short))
    (cut : ℝ) (bound : ∀ i x, x ∈ short → ‖A i (j x)‖ < cut)
    (confine : ∀ x, ‖j x‖ < cut → j x ∈ Submodule.span ℝ (j '' short)) :
    Nonempty (SplitData R r L) := by
  let W := Submodule.span ℝ (j '' short)
  have stable (i : Fin k) : W ≤ W.comap (A i) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨x,hx,rfl⟩
    change A i (j x) ∈ W
    rw [← compat]
    exact confine _ (by rw [compat]; exact bound i x hx)
  let S : Submodule R L :=
    { carrier := {x | j x ∈ W}
      zero_mem' := by change j 0 ∈ W; rw [map_zero]; exact W.zero_mem
      add_mem' := by
        intro x y hx hy
        change j (x+y) ∈ W
        rw [map_add]
        exact W.add_mem hx hy
      smul_mem' := by
        intro a x hx
        change j (a • x) ∈ W
        obtain ⟨c,rfl⟩ := expansion a
        rw [Finset.sum_smul,map_sum]
        apply W.sum_mem
        intro i _
        rw [smul_assoc,map_zsmul,compat]
        exact W.toAddSubgroup.zsmul_mem (stable i hx) _ }
  refine split_of_saturated coord S ?inside outside ?sat
  case sat =>
    intro n hn x hx
    change j x ∈ W
    change j (n • x) ∈ W at hx
    rw [map_zsmul,← Int.cast_smul_eq_zsmul ℝ] at hx
    have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast hn
    simpa [smul_smul,hn'] using W.smul_mem (n : ℝ)⁻¹ hx
  case inside =>
    obtain ⟨x,hx,hne⟩ := inside
    exact ⟨x,Submodule.subset_span (Set.mem_image_of_mem j hx),hne⟩

end Q473Plus.Effect.RankTables

