import Q484.Signed.SigmaDerivativeDescent
import Q484.Signed.SigmaConstantDescent
import Q484.Signed.SigmaKahlerGenerator

namespace Q484.Signed
open KaehlerDifferential

theorem sigma_scale_field {K U : Type*} [Field K] [Field U] [CharZero U] [Algebra K U]
    (F : Subfield K) [IsAlgClosed F] [Algebra F U]
    (hF : ∀ z : F, algebraMap F U z = algebraMap K U z.val) (a b x y : U) (δ : Derivation K U U) (l : K)
    (ta : Transcendental K a) (ab : IsAlgebraic (IntermediateField.adjoin F ({a} : Set U)) b)
    (nb : b ≠ 0) (dx : δ a = 2*b)
    (db : δ b ∈ IntermediateField.adjoin F ({a,b} : Set U))
    (ex : x ∈ IntermediateField.adjoin F ({a,b} : Set U))
    (ey : y ∈ IntermediateField.adjoin F ({a,b} : Set U))
    (hw : sigmaInvariantForm K x y = l • sigmaInvariantForm K a b) :
    l ∈ F := by
  have hb : 2*b ≠ 0 := mul_ne_zero (by norm_num) nb
  have e := congrArg δ.liftKaehlerDifferential hw
  unfold sigmaInvariantForm at e
  rw [← algebraMap_smul U l, map_smul, map_smul, map_smul,
    Derivation.liftKaehlerDifferential_comp_D, Derivation.liftKaehlerDifferential_comp_D,
    dx, smul_eq_mul, smul_eq_mul, smul_eq_mul, inv_mul_cancel₀ hb, mul_one] at e
  let H := IntermediateField.adjoin F ({a,b} : Set U)
  have tb : b ∈ H := IntermediateField.subset_adjoin F _ (by simp)
  have two : (2 : U) ∈ H := by simpa using H.add_mem H.one_mem H.one_mem
  have da : δ a ∈ H := by
    rw [dx]
    exact H.mul_mem two tb
  have dx' := sigma_derivative_descent F δ a b da db x ex hF
  have hl : algebraMap K U l ∈ H := by
    rw [← e]
    exact H.mul_mem (H.inv_mem (H.mul_mem two ey)) dx'
  exact sigma_constant_descent F hF a l ta (sigma_adjoin_algebraic F a b ab _ hl)

end Q484.Signed
