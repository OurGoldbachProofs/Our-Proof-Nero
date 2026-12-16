import Q484.Local.WaveShear
import Q484.Local.RankMinor
import Q484.Tensor.Rank

namespace Q484.Local
open Module

variable {F K I : Type} [Field F] [Field K] [Fintype I] [DecidableEq I]

theorem wave_rank_scalar (σ : F →+* K) (M : Matrix I I F) :
    (M.map σ).rank ≤ M.rank := by
  obtain ⟨c, hc⟩ := select_independent_columns M M.rank rfl
  have hspan : Submodule.span F (Set.range (M.col ∘ c)) =
      Submodule.span F (Set.range M.col) := by
    apply Submodule.eq_of_le_of_finrank_eq
    · exact Submodule.span_mono (Set.range_comp_subset_range _ _)
    · rw [finrank_span_eq_card hc, Fintype.card_fin, ← Matrix.rank_eq_finrank_span_cols]
  have transport (x : I → F) (hx : x ∈ Submodule.span F (Set.range (M.col ∘ c))) :
      (fun i => σ (x i)) ∈ Submodule.span K (Set.range ((M.map σ).col ∘ c)) := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact Submodule.subset_span ⟨j, rfl⟩
    | zero =>
      simp only [Pi.zero_apply, map_zero]
      exact (Submodule.span K (Set.range ((M.map σ).col ∘ c))).zero_mem
    | add x y _ _ h k =>
      simpa only [Pi.add_apply, map_add, Pi.add_def] using Submodule.add_mem _ h k
    | smul a x _ h =>
      simpa only [Pi.smul_apply, smul_eq_mul, map_mul, Pi.smul_def] using
        Submodule.smul_mem _ (σ a) h
  rw [Matrix.rank_eq_finrank_span_cols]
  have hle : Submodule.span K (Set.range (M.map σ).col) ≤
      Submodule.span K (Set.range ((M.map σ).col ∘ c)) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨j, rfl⟩
    exact transport (M.col j) (by rw [hspan]; exact Submodule.subset_span ⟨j, rfl⟩)
  refine (Submodule.finrank_mono hle).trans ?_
  obtain ⟨J, a, ha, hs, hi⟩ := exists_linearIndependent' K ((M.map σ).col ∘ c)
  let _ : Fintype J := Fintype.ofInjective a ha
  rw [← hs, finrank_span_eq_card hi]
  simpa using Fintype.card_le_of_injective a ha

theorem whole_error_rank (σ : F →+* K) (π : Equiv.Perm I)
    (A U : Matrix I I F) (original sample : Matrix I I K) :
    (A.map σ - original + sample * (1 - (waveShear π U).map σ)).rank ≤
      (A.map σ - original).rank + (1 - U).rank := by
  have he : 1 - (waveShear π U).map σ = ((1 - U : Matrix I I F).map σ).submatrix π π := by
    ext i j
    simp [waveShear, Matrix.one_apply, apply_ite σ]
  refine (Q484.Tensor.rankSumBound _ _).trans (Nat.add_le_add le_rfl
    ((Matrix.rank_mul_le_right _ _).trans ?_))
  rw [he, Matrix.rank_submatrix]
  exact wave_rank_scalar _ _

theorem whole_both_rank (σ : F →+* K) (π : Equiv.Perm I)
    (A V U : Matrix I I F) (original sample : Matrix I I K) (unused : ℕ)
    (hu : (A.map σ - original).rank ≤ unused) :
    ((A * V).map σ - original + sample * (1 - (waveShear π U).map σ)).rank ≤
      unused + (1 - V).rank + (1 - U).rank := by
  refine (whole_error_rank σ π (A * V) U original sample).trans (Nat.add_le_add ?_ le_rfl)
  have he : (A * V).map σ - original =
      (A.map σ - original) + (-A.map σ) * ((1 - V : Matrix I I F).map σ) := by
    have hm : (A * V).map σ = A.map σ * V.map σ := by
      ext i j
      simp [Matrix.mul_apply, map_sum]
    have hs : (1 - V : Matrix I I F).map σ = 1 - V.map σ := by
      ext i j
      simp [Matrix.one_apply, apply_ite σ]
    rw [hm, hs, mul_sub, mul_one, neg_mul]
    abel
  rw [he]
  exact (Q484.Tensor.rankSumBound _ _).trans
    (Nat.add_le_add hu ((Matrix.rank_mul_le_right _ _).trans (wave_rank_scalar _ _)))

end Q484.Local
