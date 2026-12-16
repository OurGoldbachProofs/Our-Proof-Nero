import Q484.FourierCut.GridLift
import Q484.Tubes.Labels

open scoped TensorProduct
namespace Q484.FourierCut
open Q484.Tubes Q484.Readout Q484.Main Matrix
noncomputable section

variable {n N : ℕ} [NeZero N] {V G : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup G]

def gridDigits (x : FullGrid (Fin n) N) (a : Option (Fin n)) : Fin n → Fin N :=
  fun i => let z := match a with | none => x.2.1 i | some j => x.2.2 j i
           ⟨z.val, ZMod.val_lt z⟩

def gridShift (exp : V →+ G) (mark : V) (x : FullGrid (Fin n) N) : Option (Fin n) → G
  | none => exp (((x.1.val : ℂ) / N) • mark)
  | some _ => 0

variable (exp : V →+ G) (basis : Module.Basis (Fin n) ℤ exp.ker)
    (comparison : (ℂ ⊗[ℤ] exp.ker) ≃ₗ[ℂ] V)

theorem gridLog_label (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (x : FullGrid (Fin n) N) (a : Option (Fin n)) :
    exp (t.symm (gridLog ((basis.baseChange ℂ).map comparison).equivFun.symm t mark x a)) =
      gridShift exp mark x a + label exp basis comparison (gridPoint (gridDigits x a)) := by
  let e := ((basis.baseChange ℂ).map comparison).equivFun.symm
  have hp (v : Fin n → ZMod N) :
      exp (t.symm ((N : ℂ)⁻¹ • (periodMatrix e t *ᵥ (fun i => ((v i).val : ℂ))))) =
        label exp basis comparison (gridPoint (N := N) (fun i => ⟨(v i).val, ZMod.val_lt _⟩)) := by
    rw [periodMatrix_apply, map_smul, LinearEquiv.symm_apply_apply, ← map_smul]
    unfold label e
    rw [Module.Basis.equivFun_symm_apply]
    apply congrArg exp
    apply Finset.sum_congr rfl
    intro i _
    simp only [Module.Basis.map_apply, Module.Basis.baseChange_apply, Pi.smul_apply,
      smul_eq_mul, gridPoint, Complex.ofReal_mul, Complex.ofReal_inv, Complex.ofReal_natCast,
      div_eq_inv_mul]
  change exp (t.symm (gridLog e t mark x a)) = _
  cases a with
  | none =>
    rw [gridLog, smul_add, map_add, map_add, hp, gridShift, smul_smul,
      map_smul, LinearEquiv.symm_apply_apply, div_eq_inv_mul]
    <;> rfl
  | some j =>
    rw [gridLog, gridShift, zero_add]
    exact hp (x.2.2 j)

theorem gridLog_label_of_basis (e : (Fin n → ℂ) ≃ₗ[ℂ] V)
    (he : ∀ i, e (Pi.single i 1) = comparison (1 ⊗ₜ[ℤ] basis i))
    (t : V ≃ₗ[ℂ] (Fin n → ℂ)) (mark : V)
    (x : FullGrid (Fin n) N) (a : Option (Fin n)) :
    exp (t.symm (gridLog e t mark x a)) =
      gridShift exp mark x a + label exp basis comparison (gridPoint (gridDigits x a)) := by
  have h : e = ((basis.baseChange ℂ).map comparison).equivFun.symm := by
    apply LinearEquiv.toLinearMap_injective
    apply (Pi.basisFun ℂ (Fin n)).ext
    intro i
    simp only [LinearEquiv.coe_coe, Pi.basisFun_apply, he,
      Module.Basis.equivFun_symm_apply, Pi.single_apply, ite_smul, zero_smul, one_smul]
    simp [Module.Basis.map_apply, Module.Basis.baseChange_apply]
  rw [h]
  exact gridLog_label exp basis comparison t mark x a

end
end Q484.FourierCut
