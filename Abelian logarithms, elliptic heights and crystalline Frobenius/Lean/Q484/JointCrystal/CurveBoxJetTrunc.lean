import Mathlib

namespace Q484.JointCrystal
open PowerSeries
noncomputable section

private theorem jetFirst {K : Type*} [Field K] (F : PowerSeries K) :
    coeff 1 F = constantCoeff (derivative F) := by
  rw [← coeff_zero_eq_constantCoeff,coeff_derivative]
  simp

def curveBoxJetTrunc (K : Type*) [Field K] : PowerSeries K →+* DualNumber K where
  toFun F := (constantCoeff F,coeff 1 F)
  map_zero' := TrivSqZeroExt.ext (map_zero constantCoeff) (map_zero (coeff 1))
  map_one' := TrivSqZeroExt.ext (map_one constantCoeff) (by
    change coeff 1 (1 : PowerSeries K) = 0
    simp [jetFirst])
  map_add' F G := TrivSqZeroExt.ext (map_add constantCoeff F G) (map_add (coeff 1) F G)
  map_mul' F G := TrivSqZeroExt.ext (map_mul constantCoeff F G) (by
    change coeff 1 (F*G) = constantCoeff F * coeff 1 G + coeff 1 F * constantCoeff G
    rw [jetFirst,Derivation.leibniz,smul_eq_mul,smul_eq_mul,map_add,map_mul,map_mul,
      jetFirst,jetFirst,mul_comm (constantCoeff G)])

variable {K : Type*} [Field K]

@[simp] theorem curveBoxJetTrunc_fst (F : PowerSeries K) :
    (curveBoxJetTrunc K F).fst = constantCoeff F := rfl

@[simp] theorem curveBoxJetTrunc_snd (F : PowerSeries K) :
    (curveBoxJetTrunc K F).snd = coeff 1 F := rfl

@[simp] theorem curveBoxJetTrunc_X :
    curveBoxJetTrunc K X = TrivSqZeroExt.inr (1 : K) := by
  apply TrivSqZeroExt.ext <;> simp [coeff_X]

@[simp] theorem curveBoxJetTrunc_C (a : K) :
    curveBoxJetTrunc K (C a) = TrivSqZeroExt.inl a := by
  apply TrivSqZeroExt.ext <;> simp [coeff_C]

theorem curveBoxJetTrunc_comp_C :
    (curveBoxJetTrunc K).comp C = TrivSqZeroExt.inlHom K K := by
  exact RingHom.ext curveBoxJetTrunc_C

theorem curveBoxJetTrunc_fst_comp :
    (TrivSqZeroExt.fstHom K K K).toRingHom.comp (curveBoxJetTrunc K) = constantCoeff := by
  exact RingHom.ext (fun _ => rfl)

end
end Q484.JointCrystal

