import Q484.JointCrystal.CurveTateFinite

namespace Q484.Height
open Q484.JointCrystal
noncomputable section
variable {N : ℕ} {D Γ : Type} [AddCommGroup D] [Group Γ] [DistribMulAction Γ D]

private def rebase (b c : killedBy N D ≃+ ZMod N × ZMod N)
    (X : Mat2 (ZMod N)) : Mat2 (ZMod N) :=
  Matrix.of fun i j => if i = 0 then (c (b.symm (X 0 j,X 1 j))).1
    else (c (b.symm (X 0 j,X 1 j))).2

private theorem rebase_mul (b c : killedBy N D ≃+ ZMod N × ZMod N)
    (X : Mat2 (ZMod N)) : rebase b c X = rebase b c 1 * X := by
  let f := (b.symm.trans c).toAddMonoidHom.toZModLinearMap N
  have he (j : Fin 2) : f (X 0 j,X 1 j) =
      X 0 j • f (1,0) + X 1 j • f (0,1) := by
    rw [← map_smul, ← map_smul, ← map_add]
    congr 1
    apply Prod.ext <;> simp
  have hf (j : Fin 2) : c (b.symm (X 0 j,X 1 j)) =
      X 0 j • c (b.symm (1,0)) + X 1 j • c (b.symm (0,1)) := he j
  ext i j
  fin_cases i <;> simp [rebase,Matrix.mul_apply,Fin.sum_univ_two,hf] <;> ring

private theorem rebase_inv (b c : killedBy N D ≃+ ZMod N × ZMod N) :
    rebase b c 1 * rebase c b 1 = 1 := by
  rw [← rebase_mul]
  ext i j
  fin_cases i <;> simp [rebase] <;> rfl

theorem pureBlock_rebase (b c : killedBy N D ≃+ ZMod N × ZMod N) :
    ∃ U : (Mat2 (ZMod N))ˣ, ∀ (g : Γ) X,
      pureBlock N c g X = U.val * pureBlock N b g ((U⁻¹).val * X) := by
  refine ⟨⟨rebase b c 1,rebase c b 1,rebase_inv b c,rebase_inv c b⟩,?_⟩
  intro g X
  change pureBlock N c g X = rebase b c 1 * pureBlock N b g (rebase c b 1 * X)
  rw [← rebase_mul c b, ← rebase_mul b c]
  ext i j
  fin_cases i <;> simp [rebase,pureBlock,Q484.Height.pureColumn]

end
end Q484.Height

