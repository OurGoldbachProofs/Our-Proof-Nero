import Q473Plus.Surface.BlockSymplectic
import Q473Plus.Surface.BlockReindex

namespace Q473Plus.Surface
open Matrix
variable (R : Type*) [CommRing R] (n : ℕ)

def blockForm : LinearMap.BilinForm R (Fin (2*n) → R) :=
  (J (Fin n) R).toBilin'.comp (blockVector R n).toLinearMap (blockVector R n).toLinearMap

theorem blockForm_alt (x : Fin (2*n) → R) : blockForm R n x x = 0 := by
  let v := blockVector R n x
  change (J (Fin n) R).toBilin' v v = 0
  rw [Matrix.toBilin'_apply',J,Matrix.fromBlocks_mulVec]
  simp [Matrix.neg_mulVec,dotProduct,Fintype.sum_sum_type,Finset.sum_neg_distrib,mul_comm]

theorem blockForm_pair (hn : 0 < n) : ∃ a b, blockForm R n a b = 1 := by
  let i : Fin n := ⟨0,hn⟩
  let a : Fin n ⊕ Fin n → R := Pi.single (Sum.inr i) 1
  let b : Fin n ⊕ Fin n → R := Pi.single (Sum.inl i) 1
  refine ⟨(blockVector R n).symm a,(blockVector R n).symm b,?_⟩
  change (J (Fin n) R).toBilin' (blockVector R n ((blockVector R n).symm a))
    (blockVector R n ((blockVector R n).symm b)) = 1
  rw [LinearEquiv.apply_symm_apply,LinearEquiv.apply_symm_apply]
  simp [a,b,J]

theorem matrix_of_equiv {I : Type*} [Fintype I] [DecidableEq I]
    (e : (I → R) ≃ₗ[R] (I → R)) :
    ∃ g : Matrix.GeneralLinearGroup I R, ∀ x, g.val *ᵥ x = e x := by
  let f := LinearMap.GeneralLinearGroup.ofLinearEquiv e
  let g : Matrix.GeneralLinearGroup I R := Matrix.GeneralLinearGroup.toLin.symm f
  have eq : Matrix.GeneralLinearGroup.toLin g = f := MulEquiv.apply_symm_apply _ f
  refine ⟨g,?_⟩
  intro x
  exact congrArg (fun u : LinearMap.GeneralLinearGroup R (I → R) => u.val x) eq

theorem blockForm_full (e : (Fin (2*n) → R) ≃ₗ[R] (Fin (2*n) → R))
    (he : ∀ x y, blockForm R n (e x) (e y) = blockForm R n x y) :
    ∃ z : blockGSp R n, ∀ x, (((blockGL R n).symm.toMonoidHom.comp
      (blockGSp R n).subtype) z).val.mulVec x = e x := by
  obtain ⟨g,hg⟩ := matrix_of_equiv R e
  let u := blockGL R n g
  have hu (x) : u.val *ᵥ blockVector R n x = blockVector R n (e x) := by
    rw [← hg]
    exact (blockMatrix_mulVec g.val x).symm
  have mem : u ∈ blockGSp R n := by
    refine ⟨1,?_⟩
    rw [Units.val_one,one_smul]
    apply Matrix.toBilin'.injective
    rw [← Matrix.toBilin'_comp]
    apply LinearMap.ext
    intro x
    apply LinearMap.ext
    intro y
    obtain ⟨a,rfl⟩ := (blockVector R n).surjective x
    obtain ⟨b,rfl⟩ := (blockVector R n).surjective y
    change (J (Fin n) R).toBilin' (u.val *ᵥ blockVector R n a) (u.val *ᵥ blockVector R n b) = _
    rw [hu,hu]
    exact he a b
  refine ⟨⟨u,mem⟩,?_⟩
  intro x
  change ((blockGL R n).symm (blockGL R n g)).val *ᵥ x = e x
  rw [MulEquiv.symm_apply_apply,hg]

end Q473Plus.Surface

