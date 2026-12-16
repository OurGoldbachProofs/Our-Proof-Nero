import Mathlib

namespace Q484.Local

open Matrix Module

variable {K R C : Type*} [Field K] [Fintype R] [Fintype C]

theorem select_independent_columns (A : Matrix R C K) (n : ℕ) (hn : A.rank = n) :
    ∃ c : Fin n → C, LinearIndependent K (A.col ∘ c) := by
  classical
  obtain ⟨ι, a, ha, hs, hi⟩ := exists_linearIndependent' K A.col
  letI : Fintype ι := Fintype.ofInjective a ha
  have hc : Fintype.card ι = n := by
    rw [← hn, Matrix.rank_eq_finrank_span_cols, ← hs, finrank_span_eq_card hi]
  let e := (Fintype.equivFinOfCardEq hc).symm
  exact ⟨a ∘ e, hi.comp e e.injective⟩

/-- First select a column basis, then a row basis of that restriction. -/
theorem exists_rank_minor (A : Matrix R C K) :
    ∃ (r : Fin A.rank → R) (c : Fin A.rank → C), (A.submatrix r c).det ≠ 0 := by
  obtain ⟨c, hc⟩ := select_independent_columns A A.rank rfl
  let M := A.submatrix id c
  have hi : LinearIndependent K M.col := hc
  have hr : M.transpose.rank = A.rank := by
    rw [Matrix.rank_transpose, Matrix.rank_eq_finrank_span_cols, finrank_span_eq_card hi,
      Fintype.card_fin]
  obtain ⟨r, h⟩ := select_independent_columns M.transpose A.rank hr
  refine ⟨r, c, ?_⟩
  apply isUnit_iff_ne_zero.mp
  apply (Matrix.isUnit_iff_isUnit_det _).mp
  apply Matrix.linearIndependent_row_iff_isUnit.mp
  exact h

end Q484.Local
