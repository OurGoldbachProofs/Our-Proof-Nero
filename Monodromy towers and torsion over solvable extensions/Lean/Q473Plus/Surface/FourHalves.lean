import Q473Plus.Surface.BlockForm
import Q473Plus.Surface.InverseTranspose
import Q473Plus.Surface.BlockDual
import Q473Plus.Surface.AdelicAway
import Q473Plus.Surface.StandardChart

namespace Q473Plus.Surface
open Matrix Q473Plus.Exact.Words
variable (R : Type*) [CommRing R]

def fourHalves : (Fin 4 → R) ≃ₗ[R] Space R where
  toFun x := (![x 0,x 1],![x 2,x 3])
  invFun v := ![v.1 0,v.1 1,v.2 0,v.2 1]
  left_inv v := by funext i; fin_cases i <;> rfl
  right_inv v := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  map_add' x y := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl
  map_smul' a x := by apply Prod.ext <;> funext i <;> fin_cases i <;> rfl

theorem fourHalves_pair (x y : Fin 4 → R) :
    splitPair (fourHalves R x) (fourHalves R y) = standardPair x y := by
  simp [fourHalves,splitPair,standardPair,Fin.sum_univ_two,mul_comm]

theorem fourHalves_block (x y : Fin 4 → R) : blockForm R 2 x y = -standardPair x y := by
  let v := blockVector R 2 x
  let u := blockVector R 2 y
  change (J (Fin 2) R).toBilin' v u = _
  rw [Matrix.toBilin'_apply',J,Matrix.fromBlocks_mulVec]
  simp only [zero_mulVec,neg_mulVec,one_mulVec,zero_add,add_zero,dotProduct,
    Fintype.sum_sum_type,Fin.sum_univ_two,Sum.elim_inl,Sum.elim_inr,Pi.neg_apply,Function.comp_apply]
  change x 0 * -y 2 + x 1 * -y 3 + (x 2 * y 0 + x 3 * y 1) = _
  unfold standardPair
  ring

variable {p : ℕ} [Fact p.Prime]

theorem standard_full (G : Subgroup (Matrix.GeneralLinearGroup (Fin 4) ℤ_[p]))
    (symp : standardDualGroup G)
    (e : Space ℤ_[p] ≃ₗ[ℤ_[p]] Space ℤ_[p])
    (he : ∀ x y, splitPair (e x) (e y) = splitPair x y) :
    ∃ g : G, ∀ x, fourHalves ℤ_[p] (g.val.val *ᵥ x) = e (fourHalves ℤ_[p] x) := by
  let T := fourHalves ℤ_[p]
  let E := (T.trans e).trans T.symm
  have hE x : T (E x) = e (T x) := T.apply_symm_apply _
  have inv : ∀ x y, blockForm ℤ_[p] 2 (E x) (E y) = blockForm ℤ_[p] 2 x y := by
    intro x y
    rw [fourHalves_block,fourHalves_block,← fourHalves_pair,← fourHalves_pair ℤ_[p] x y,
      hE,hE,he]
  obtain ⟨z,hz⟩ := blockForm_full ℤ_[p] 2 E inv
  let g := (blockGL ℤ_[p] 2).symm z.val
  have hg : g ∈ G := by
    apply (symp g).mpr
    let u := blockDual ℤ_[p] 2 z
    obtain ⟨μ,P⟩ := u.property
    refine ⟨μ.val,?_⟩
    intro x y
    have eq (v : Fin 4 → ℤ_[p]) :
        blockVector ℤ_[p] 2 ((g⁻¹).valᵀ *ᵥ v) = u.val.val *ᵥ blockVector ℤ_[p] 2 v := by
      rw [blockMatrix_transpose_mulVec]
      have h : blockMatrix ℤ_[p] 2 (g⁻¹).val = (z.val⁻¹).val := by
        change (blockGL ℤ_[p] 2 g⁻¹).val = _
        rw [map_inv,show blockGL ℤ_[p] 2 g = z.val from MulEquiv.apply_symm_apply _ _]
      rw [h]
      rfl
    apply neg_injective
    rw [← mul_neg,← fourHalves_block,← fourHalves_block]
    change (J (Fin 2) ℤ_[p]).toBilin' (blockVector ℤ_[p] 2 ((g⁻¹).valᵀ *ᵥ x))
      (blockVector ℤ_[p] 2 ((g⁻¹).valᵀ *ᵥ y)) = _
    rw [eq,eq]
    have B := Matrix.toBilin'_comp (J (Fin 2) ℤ_[p]) u.val.val u.val.val
    rw [P,map_smul] at B
    exact DFunLike.congr_fun (DFunLike.congr_fun B (blockVector ℤ_[p] 2 x)) (blockVector ℤ_[p] 2 y)
  refine ⟨⟨g,hg⟩,?_⟩
  intro x
  exact (congrArg T (hz x)).trans (hE x)

end Q473Plus.Surface

