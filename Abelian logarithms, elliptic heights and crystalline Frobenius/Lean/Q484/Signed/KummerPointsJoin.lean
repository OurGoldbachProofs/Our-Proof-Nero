import Q484.Signed.KummerPoints
import Q484.Signed.KummerTensorHom
import Q484.Signed.KummerCharPadic

namespace Q484.Signed
open scoped TensorProduct
noncomputable section

variable (p : ℕ) [Fact p.Prime] (P : Type*) [AddCommGroup P]

def kummerPointsEquiv :
    KummerChar (P ⊗[ℤ] ↥(kummerPrimary p)) ≃+ (P →ₗ[ℤ] ℤ_[p]) := by
  let e := kummerCharPadic p
  refine (kummerTensorHom P ↥(kummerPrimary p)).trans
    { toFun := fun f => e.toAddMonoidHom.toIntLinearMap.comp f
      invFun := fun f => e.symm.toAddMonoidHom.toIntLinearMap.comp f
      left_inv := ?_
      right_inv := ?_
      map_add' := ?_ }
  · intro f
    exact LinearMap.ext fun x => e.symm_apply_apply (f x)
  · intro f
    exact LinearMap.ext fun x => e.apply_symm_apply (f x)
  · intro f g
    exact LinearMap.ext fun x => e.map_add (f x) (g x)

variable [hP : Module.Finite ℤ P] [Module ℤ_[p] (KummerChar (P ⊗[ℤ] ↥(kummerPrimary p)))]

include hP in
theorem kummerPointsFinite :
    Module.Finite ℤ_[p] (KummerChar (P ⊗[ℤ] ↥(kummerPrimary p))) :=
  Module.Finite.of_basis (kummerPointsIntegralBasisOfEquiv p P _ (kummerPointsEquiv p P))

def kummerPointsBasis :
    Module.Basis (Fin (Module.finrank ℤ P)) ℚ_[p]
      (ℚ_[p] ⊗[ℤ_[p]] KummerChar (P ⊗[ℤ] ↥(kummerPrimary p))) :=
  kummerPointsBasisOfEquiv p P _ (kummerPointsEquiv p P)

include hP in
theorem kummerPointsRank :
    Module.finrank ℚ_[p] (ℚ_[p] ⊗[ℤ_[p]] KummerChar (P ⊗[ℤ] ↥(kummerPrimary p))) =
      Module.finrank ℤ P := by
  rw [Module.finrank_eq_card_basis (kummerPointsBasis p P), Fintype.card_fin]

end
end Q484.Signed

