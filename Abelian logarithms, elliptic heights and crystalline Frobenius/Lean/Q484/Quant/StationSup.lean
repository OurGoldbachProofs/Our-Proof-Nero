import Q484.Quant.DiscEmbeddingStation

namespace Q484.Quant

variable {I J : Type} [Fintype I] [Fintype J]

noncomputable def entryRead (i : I) (j : J) : (I × J → ℂ) →L[ℂ] ℂ :=
  ContinuousLinearMap.proj (i,j)

theorem entryRead_norm (i : I) (j : J) : ‖entryRead i j‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  rw [one_mul]
  exact norm_le_pi_norm x (i,j)

theorem station_sup {F : Type} [Field F] [NumberField F]
    (σ : F →ₐ[ℚ] ℂ) (M : Matrix I J F) (Y : I → J → ℂ)
    {W gap : ℝ} (hw : 0 ≤ W) (hg : 0 ≤ gap)
    (hx : ∀ i j, ‖σ (M i j)‖ + 1 ≤ (2:ℝ)^W)
    (hy : ∀ i j, ‖σ (M i j) - Y i j‖ ≤ gap) :
    let X := fun ij : I × J => σ (M ij.1 ij.2)
    let Z := fun ij : I × J => Y ij.1 ij.2
    (∀ i j, σ (M i j) = entryRead i j X) ∧
    (∀ i j, Y i j = entryRead i j Z) ∧ ‖X‖ + 1 ≤ (2:ℝ)^W ∧ ‖X - Z‖ ≤ gap := by
  intro X Z
  refine ⟨fun _ _ => rfl,fun _ _ => rfl,?_,?_⟩
  · apply (le_sub_iff_add_le).mp
    apply (pi_norm_le_iff_of_nonneg (sub_nonneg.mpr
      (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hw))).mpr
    exact fun ij => (le_sub_iff_add_le).mpr (hx ij.1 ij.2)
  · exact (pi_norm_le_iff_of_nonneg hg).mpr fun ij => hy ij.1 ij.2

end Q484.Quant
