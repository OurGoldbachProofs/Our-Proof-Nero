import Q484.Compression.FourierMatrix

noncomputable section
namespace Q484.Compression

variable {I G : Type*} [AddCommGroup G] [Fintype G]

theorem character_coord_inner (χ : AddChar G ℂ) (f : G → ℂ) :
    (AddChar.complexBasis G).repr f χ =
      RCLike.wInner (𝕜 := ℂ) RCLike.cWeight (χ : G → ℂ) f := by
  classical
  let L : (G → ℂ) →ₗ[ℂ] ℂ :=
    { toFun := fun g => RCLike.wInner (𝕜 := ℂ) RCLike.cWeight (χ : G → ℂ) g
      map_add' := fun _ _ => RCLike.wInner_add_right _ _ _ _
      map_smul' := fun r g => RCLike.wInner_smul_right r _ _ g }
  have h : (AddChar.complexBasis G).coord χ = L := by
    apply (AddChar.complexBasis G).ext
    intro ψ
    change (AddChar.complexBasis G).repr (AddChar.complexBasis G ψ) χ =
      RCLike.wInner (𝕜 := ℂ) RCLike.cWeight (χ : G → ℂ) (AddChar.complexBasis G ψ)
    rw [Module.Basis.repr_self_apply, AddChar.complexBasis_apply,
      AddChar.wInner_cWeight_eq_boole]
    simp [eq_comm]
  exact DFunLike.congr_fun h f

private theorem fourier_eval (f : I × G → ℂ) (i : I) (χ : AddChar G ℂ) :
    (blockFourier I G).toLinearMap f (i, χ) =
      (AddChar.complexBasis G).repr (fun y => f (i, y)) χ := rfl

private theorem inverse_eval (f : I × AddChar G ℂ → ℂ) (i : I) (x : G) :
    (blockFourier I G).symm.toLinearMap f (i, x) =
      (AddChar.complexBasis G).equivFun.symm (fun ψ => f (i, ψ)) x := rfl

variable [Fintype I] [DecidableEq I] [DecidableEq G] [DecidableEq (AddChar G ℂ)]

theorem norm_blockFourierMatrix_le_one (p : I × AddChar G ℂ) (q : I × G) :
    ‖blockFourierMatrix I G p q‖ ≤ 1 := by
  obtain ⟨i, χ⟩ := p
  obtain ⟨j, x⟩ := q
  rw [blockFourierMatrix, LinearMap.toMatrix'_apply]
  rw [fourier_eval]
  rw [character_coord_inner, RCLike.wInner, Finset.sum_eq_single x]
  · by_cases h : i = j
    · subst i
      have hc : (1 : ℝ) ≤ Fintype.card G := by
        exact_mod_cast Nat.succ_le_of_lt (Fintype.card_pos (α := G))
      simpa [RCLike.cWeight, norm_smul, RCLike.inner_apply, χ.norm_apply]
        using (inv_le_one_of_one_le₀ hc)
    · simp [Pi.single_apply, h, Ne.symm h]
  · intro y _ hy
    simp [Pi.single_apply, hy, Ne.symm hy]
  · simp

theorem norm_blockFourierInverse_le_one (p : I × G) (q : I × AddChar G ℂ) :
    ‖blockFourierInverse I G p q‖ ≤ 1 := by
  obtain ⟨i, x⟩ := p
  obtain ⟨j, χ⟩ := q
  rw [blockFourierInverse, LinearMap.toMatrix'_apply]
  rw [inverse_eval]
  rw [Module.Basis.equivFun_symm_apply, Finset.sum_eq_single χ]
  · by_cases h : i = j
    · subst i
      simp [χ.norm_apply]
    · simp [Pi.single_apply, h, Ne.symm h]
  · intro ψ _ hψ
    simp [Pi.single_apply, hψ, Ne.symm hψ]
  · simp

end Q484.Compression
