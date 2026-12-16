import Mathlib

namespace Q484.Rank

variable {K : Type*} [Field K] [CharZero K]

/-- Rational independence in the surface example of §10. -/
theorem counter_linearIndependent {u i : K} (hu : u ≠ 0) (hi : i ^ 2 = -1) :
    LinearIndependent ℚ ![u, i * u] := by
  rw [Fintype.linearIndependent_iff]
  intro c h j
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
    Rat.smul_def] at h
  have hz : (c 0 : K) + (c 1 : K) * i = 0 :=
    (mul_eq_zero.mp (show ((c 0 : K) + (c 1 : K) * i) * u = 0 by
      rw [add_mul, mul_assoc]
      exact h)).resolve_right hu
  have hn : (c 0 : K) ^ 2 + (c 1 : K) ^ 2 = 0 := by
    rw [eq_neg_of_add_eq_zero_left hz, neg_sq, mul_pow, hi]
    ring
  have hq : c 0 ^ 2 + c 1 ^ 2 = 0 := by exact_mod_cast hn
  fin_cases j
  · exact (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c 1)] : c 0 ^ 2 = 0))
  · exact (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (c 0)] : c 1 ^ 2 = 0))

theorem counter_span (u i : K) :
    Submodule.span ℚ (Set.range fun p : Fin 2 × Fin 2 =>
      !![u, i * u; i * u, -u] p.1 p.2) =
    Submodule.span ℚ (Set.range ![u, i * u]) := by
  apply le_antisymm
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨⟨r, s⟩, rfl⟩
    have h₀ : u ∈ Submodule.span ℚ (Set.range ![u, i * u]) :=
      Submodule.subset_span ⟨0, rfl⟩
    have h₁ : i * u ∈ Submodule.span ℚ (Set.range ![u, i * u]) :=
      Submodule.subset_span ⟨1, rfl⟩
    fin_cases r <;> fin_cases s
    · exact h₀
    · exact h₁
    · exact h₁
    · exact Submodule.neg_mem _ h₀
  · refine Submodule.span_le.mpr ?_
    rintro _ ⟨r, rfl⟩
    apply Submodule.subset_span
    exact ⟨(0, r), rfl⟩

end Q484.Rank
