import Q484.Tensor.Rank

namespace Q484.MovingCompare
open Matrix
variable {K I : Type} [Field K] [Fintype I] [DecidableEq I]

private theorem rectangle_factor_rank (A : Matrix I I K) :
    ∃ U : Matrix I (Fin A.rank) K, ∃ V : Matrix (Fin A.rank) I K, A = U * V := by
  classical
  let b := Module.finBasis K (LinearMap.range A.mulVecLin)
  let col (j : I) : LinearMap.range A.mulVecLin :=
    ⟨A.mulVecLin (Pi.single j 1), Pi.single j 1, rfl⟩
  refine ⟨Matrix.of (fun i k => (b k).val i),
    Matrix.of (fun k j => b.repr (col j) k), ?_⟩
  ext i j
  have h := congrArg (fun v : LinearMap.range A.mulVecLin => v.val i)
    (b.sum_repr (col j))
  simp only [Submodule.coe_sum, Finset.sum_apply, SetLike.val_smul,
    Pi.smul_apply, smul_eq_mul] at h
  have hc : (col j).val i = A i j := by
    change (A *ᵥ Pi.single j 1) i = A i j
    simp [Matrix.mulVec, dotProduct, Pi.single_apply]
  rw [hc] at h
  rw [Matrix.mul_apply, ← h]
  exact Finset.sum_congr rfl fun k _ => mul_comm _ _


theorem mapped_rank_le (A : Matrix I I K) (τ : K →+* ℂ) :
    (A.map τ).rank ≤ A.rank := by
  obtain ⟨U,V,he⟩ := rectangle_factor_rank A
  have he' : A.map τ = U.map τ * V.map τ := by
    ext i j
    have hij : A i j = (U * V) i j := congrArg (fun M : Matrix I I K => M i j) he
    simp [Matrix.map_apply, hij, Matrix.mul_apply, map_sum]
  rw [he']
  exact (Matrix.rank_mul_le_left _ _).trans (by simpa using (U.map τ).rank_le_card_width)

theorem right_split (Z R : Matrix I I K) (τ : K →+* ℂ)
    {core error ε : Matrix I I ℂ} {r : ℕ} (hs : Z.map τ = core + error + ε)
    (hr : (R-1).rank ≤ r) :
    ∃ L : Matrix I I ℂ, (Z*R).map τ = core + L + ε ∧ L.rank ≤ error.rank + r := by
  refine ⟨error + (Z*(R-1)).map τ, ?_, ?_⟩
  · have h : (Z*(R-1)).map τ = (Z*R).map τ - Z.map τ := by
      rw [mul_sub, Matrix.mul_one]
      ext i j
      simp only [Matrix.map_apply, Matrix.sub_apply, map_sub]
    rw [h,hs]
    abel
  · exact (Tensor.rankSumBound _ _).trans (Nat.add_le_add le_rfl
      ((mapped_rank_le _ τ).trans ((Matrix.rank_mul_le_right _ _).trans hr)))

private theorem neg_rank_le (A : Matrix I I K) : (-A).rank ≤ A.rank := by
  have h : (-1 : Matrix I I K) * A = -A := by rw [neg_mul, Matrix.one_mul]
  have hl := Matrix.rank_mul_le_right (-1 : Matrix I I K) A
  rw [h] at hl
  exact hl

theorem right_split_one_sub (Z R : Matrix I I K) (τ : K →+* ℂ)
    {core error ε : Matrix I I ℂ} {r : ℕ} (hs : Z.map τ = core + error + ε)
    (hr : (1-R).rank ≤ r) :
    ∃ L : Matrix I I ℂ, (Z*R).map τ = core + L + ε ∧ L.rank ≤ error.rank + r := by
  apply right_split Z R τ hs
  have hn := neg_rank_le (1-R)
  rw [neg_sub] at hn
  exact hn.trans hr

end Q484.MovingCompare
