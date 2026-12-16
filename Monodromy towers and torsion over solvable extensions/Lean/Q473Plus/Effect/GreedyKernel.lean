import Q473Plus.Effect.GreedyMinima

namespace Q473Plus.Effect.RankTables
open Matrix
variable {r : ℕ} {L V : Type*} [AddCommGroup L]
    [NormedAddCommGroup V] [NormedSpace ℝ V]

theorem greedy_kernel (j : L →+ V) (v : Fin r → L)
    (outside : ∀ i, j (v i) ∉ Submodule.span ℝ (j '' (v '' Set.Iio i)))
    (E : L ≃+ (Fin r → ℤ)) (P : Matrix (Fin r) (Fin r) ℤ)
    (columns : ∀ t, (fun i => P i t) = E (v t))
    (z : Fin r → ℤ) (hz : P *ᵥ z = 0) : z = 0 := by
  classical
  have sum : (∑ t, z t • v t) = 0 := by
    apply E.injective
    rw [map_sum,map_zero]
    refine Eq.trans ?_ hz
    funext i
    simp only [Finset.sum_apply,map_zsmul,← columns,Pi.smul_apply,zsmul_eq_mul,
      Int.cast_id,Matrix.mulVec,dotProduct]
    exact Finset.sum_congr rfl fun t _ => mul_comm _ _
  let S := Finset.univ.filter (fun t => z t ≠ 0)
  by_contra h
  have nonempty : S.Nonempty := by
    by_contra! he
    apply h
    funext t
    by_contra ht
    have mem : t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _,ht⟩
    simp [he] at mem
  let t := S.max' nonempty
  have nz : z t ≠ 0 := (Finset.mem_filter.mp (S.max'_mem nonempty)).2
  let W := Submodule.span ℝ (j '' (v '' Set.Iio t))
  have rest : (∑ l ∈ Finset.univ.erase t, z l • j (v l)) ∈ W := by
    apply W.sum_mem
    intro l hl
    by_cases hn : z l = 0
    · rw [hn,zero_smul]; exact W.zero_mem
    have le : l ≤ t := Finset.le_max' S l (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hn⟩)
    have lt : l < t := lt_of_le_of_ne le (Finset.mem_erase.mp hl).1
    exact W.toAddSubgroup.zsmul_mem
      (Submodule.subset_span (Set.mem_image_of_mem j (Set.mem_image_of_mem v lt))) _
  have eq := congrArg j sum
  simp only [map_sum,map_zsmul,map_zero] at eq
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ t)] at eq
  have mem : z t • j (v t) ∈ W := (eq_neg_of_add_eq_zero_left eq).symm ▸ W.neg_mem rest
  rw [← Int.cast_smul_eq_zsmul ℝ] at mem
  have hr : (z t : ℝ) ≠ 0 := by exact_mod_cast nz
  apply outside t
  simpa [smul_smul,hr] using W.smul_mem (z t : ℝ)⁻¹ mem

end Q473Plus.Effect.RankTables
