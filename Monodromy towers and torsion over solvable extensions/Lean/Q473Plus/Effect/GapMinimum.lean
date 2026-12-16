import Q473Plus.Effect.GapSpan

namespace Q473Plus.Effect.RankTables
variable {R L V : Type*} [Ring R] [AddCommGroup L] [Module R L]
    [NormedAddCommGroup V] [NormedSpace ℝ V] {r k : ℕ}

theorem split_at_gap (coord : L ≃+ (Fin r → ℤ))
    (b : Fin k → R) (expansion : ∀ a : R, ∃ c : Fin k → ℤ, a = ∑ i, c i • b i)
    (j : L →+ V) (A : Fin k → V →ₗ[ℝ] V)
    (compat : ∀ i x, j (b i • x) = A i (j x))
    (M : ℕ) (op : ∀ i x, ‖A i (j x)‖ ≤ M * ‖j x‖)
    (v : Fin r → L) (μ : ℕ → ℝ) (mono : Monotone μ)
    (length : ∀ l, ‖j (v l)‖ = μ l.val)
    (outside : ∀ l, j (v l) ∉ Submodule.span ℝ (j '' (v '' Set.Iio l)))
    (least : ∀ l x, j x ∉ Submodule.span ℝ (j '' (v '' Set.Iio l)) → μ l.val ≤ ‖j x‖)
    (i : ℕ) (hi : i+1 < r) (gap : M * μ i < μ (i+1)) :
    Nonempty (SplitData R r L) := by
  let l : Fin r := ⟨i+1,hi⟩
  let t : Fin r := ⟨i,by omega⟩
  refine split_short_span coord b expansion j A compat (v '' Set.Iio l) ?_
    ⟨v l,outside l⟩ (μ l.val) ?_ ?_
  · refine ⟨v t,⟨t,show i < i+1 from Nat.lt_succ_self i,rfl⟩,?_⟩
    intro h
    apply outside t
    rw [h,map_zero]
    exact Submodule.zero_mem _
  · rintro s _ ⟨u,hu,rfl⟩
    apply lt_of_le_of_lt (op s (v u))
    rw [length]
    have h : u.val < i+1 := hu
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (mono (Nat.le_of_lt_succ h))
      (Nat.cast_nonneg M)) gap
  · intro x hx
    by_contra h
    exact hx.not_ge (least l x h)

end Q473Plus.Effect.RankTables
