import Q484.Mixed.MaskMatrix

namespace Q484.Mixed

variable {F L I T W : Type} [Field F] [Field L] [Fintype T]

theorem map_laurent_sum (σ : F →+* L) (s : Finset W)
    (a : W → I → I → F) (y : I → T → F) (r : W → I → I → T → ℤ) :
    (∑ t ∈ s, Matrix.of (fun i j => a t i j * ∏ k, y i k ^ r t i j k)).map σ =
      ∑ t ∈ s, Matrix.of (fun i j => σ (a t i j) * ∏ k, σ (y i k) ^ r t i j k) := by
  ext i j
  simp only [Matrix.map_apply, Matrix.sum_apply, Matrix.of_apply, map_sum,
    map_mul, map_prod, map_zpow₀]

theorem mask_embedding_iff (σ : F →+* L) (a b : I → I → Prop) (M : Matrix I I F) :
    (maskMatrix a M).map σ = maskMatrix b (M.map σ) ↔
      ∀ i j, M i j ≠ 0 → (a i j ↔ b i j) := by
  classical
  constructor
  · intro h i j hn
    have he := congrArg (fun A : Matrix I I L => A i j) h
    by_cases ha : a i j <;> by_cases hb : b i j <;>
      simp [maskMatrix, ha, hb, hn] at he ⊢
    exact hn (σ.injective (he.symm.trans (map_zero σ).symm))
  · intro h
    ext i j
    by_cases hz : M i j = 0
    · by_cases ha : a i j <;> by_cases hb : b i j <;> simp [maskMatrix, ha, hb, hz]
    · by_cases hb : b i j <;> simp [maskMatrix, h i j hz, hb]

theorem common_masked_matrix_iff {S : Type} (v₀ : S) (σ : S → F →+* L)
    (mask : S → I → I → Prop) (M : Matrix I I F) :
    (∃ N : Matrix I I F, ∀ v, N.map (σ v) = maskMatrix (mask v) (M.map (σ v))) ↔
      ∀ v i j, M i j ≠ 0 → (mask v₀ i j ↔ mask v i j) := by
  constructor
  · rintro ⟨N,h⟩
    have he : N = maskMatrix (mask v₀) M := by
      have eq := (h v₀).trans ((mask_embedding_iff (σ v₀) (mask v₀) (mask v₀) M).mpr
        (fun _ _ _ => Iff.rfl)).symm
      ext i j
      exact (σ v₀).injective (congrArg (fun A : Matrix I I L => A i j) eq)
    subst N
    exact fun v => (mask_embedding_iff (σ v) _ _ M).mp (h v)
  · intro h
    exact ⟨maskMatrix (mask v₀) M, fun v => (mask_embedding_iff (σ v) _ _ M).mpr (h v)⟩

theorem common_laurent_matrix_iff {S : Type} (v₀ : S) (σ : S → F →+* L)
    (mask : S → I → I → Prop) (s : Finset W)
    (a : W → I → I → F) (y : I → T → F) (r : W → I → I → T → ℤ) :
    (∃ N : Matrix I I F, ∀ v, N.map (σ v) = maskMatrix (mask v)
      (∑ t ∈ s, Matrix.of (fun i j => σ v (a t i j) * ∏ k, σ v (y i k) ^ r t i j k))) ↔
      ∀ v i j, (∑ t ∈ s, a t i j * ∏ k, y i k ^ r t i j k) ≠ 0 →
        (mask v₀ i j ↔ mask v i j) := by
  simpa only [map_laurent_sum, Matrix.sum_apply, Matrix.of_apply] using
    common_masked_matrix_iff v₀ σ mask
      (∑ t ∈ s, Matrix.of (fun i j => a t i j * ∏ k, y i k ^ r t i j k))

end Q484.Mixed
