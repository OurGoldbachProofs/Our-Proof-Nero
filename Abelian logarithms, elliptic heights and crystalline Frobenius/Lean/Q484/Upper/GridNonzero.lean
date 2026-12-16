import Q484.Upper.GridSize

namespace Q484.Upper
open Q484.Spectral

theorem identity_pos (s d : ℕ) (hd : 0 < d) : 0 < arrayNorm (identityEntry s d) := by
  let j : Entry s d := (fun _ _ => 0, fun _ => ⟨0,hd⟩)
  apply Real.sqrt_pos.2
  refine Finset.sum_pos' (fun _ _ => sq_nonneg _) ⟨j, Finset.mem_univ _, ?_⟩
  simp [j, identityEntry]

theorem grid_nonzero {K : Type} [Field K] {s d : ℕ} (hd : 0 < d)
    (σ : K →+* ℂ) (A : Entry s d → K) {δ : ℝ} (hδ : δ < 1)
    (h : arrayNorm ((fun j => σ (A j)) - identityEntry s d) ≤
      δ * arrayNorm (identityEntry s d)) : ∃ j, A j ≠ 0 := by
  by_contra! hz
  have he : arrayNorm ((fun j => σ (A j)) - identityEntry s d) =
      arrayNorm (identityEntry s d) := by
    simp [arrayNorm, arraySq, hz]
  rw [he] at h
  exact (mul_lt_of_lt_one_left (identity_pos s d hd) hδ).not_ge h

theorem grid_relative_nonzero {K : Type} [Field K] {s d U : ℕ}
    (hu : 0 < U) (hd : 0 < d) (σ : K →+* ℂ) (A : Entry s d → K)
    (h : arrayNorm ((fun j => σ (A j)) - identityEntry s d) ≤
      1 / (2 : ℝ)^(U^400) * arrayNorm (identityEntry s d)) : ∃ j, A j ≠ 0 := by
  refine grid_nonzero hd σ A ?_ h
  rw [div_lt_iff₀ (by positivity), one_mul]
  exact one_lt_pow₀ (by norm_num) (by positivity : U^400 ≠ 0)

end Q484.Upper
