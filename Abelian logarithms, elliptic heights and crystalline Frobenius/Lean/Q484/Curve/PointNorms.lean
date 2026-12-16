import Q484.Curve.KummerHalf

namespace Q484.Curve
open Polynomial
noncomputable section

theorem thetaNorms : Algebra.norm ℚ descentTheta = 1 ∧
    Algebra.norm ℚ (descentTheta - 1) = 1 := by
  let p := AdjoinRoot.powerBasis (descentQuinticMonic ℚ).ne_zero
  have d : p.dim = 5 := (AdjoinRoot.powerBasis_dim _).trans (descentQuinticDegree ℚ)
  have hm : minpoly ℚ p.gen = descentQuintic ℚ := by
    symm
    apply minpoly.eq_of_irreducible_of_monic descentQuinticRat
    · change aeval (AdjoinRoot.root (descentQuintic ℚ)) (descentQuintic ℚ) = 0
      erw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    · exact descentQuinticMonic ℚ
  constructor
  · change Algebra.norm ℚ p.gen = 1
    erw [Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly p, hm, d]
    norm_num [descentQuintic, coeff_X_pow]
  · have he := Matrix.eval_charpoly (Algebra.leftMulMatrix p.basis p.gen) 1
    erw [charpoly_leftMulMatrix, hm, map_one] at he
    have hd : (1 - Algebra.leftMulMatrix p.basis p.gen).det = -1 := by
      rw [← he]
      norm_num [descentQuintic]
    change Algebra.norm ℚ (p.gen - 1) = 1
    erw [Algebra.norm_eq_matrix_det p.basis, map_sub, map_one,
      ← neg_sub 1, Matrix.det_neg, hd, Fintype.card_fin, d]
    norm_num

def classNorm : UnitClasses DescentField →ₗ[ZMod 2] UnitClasses ℚ :=
  onModTwo (Units.map (Algebra.norm ℚ : DescentField →* ℚ)).toAdditive

theorem classNorm_unit (u : DescentFieldˣ) (hu : Algebra.norm ℚ (u : DescentField) = 1) :
    classNorm (unitProjection DescentField u).toAdd = 0 := by
  have e : Units.map (Algebra.norm ℚ : DescentField →* ℚ) u = 1 := Units.ext hu
  change (unitProjection ℚ (Units.map (Algebra.norm ℚ : DescentField →* ℚ) u)).toAdd = 0
  rw [e, map_one]
  rfl

theorem pointNorms :
    let q := unitProjection DescentField
    let N := fun a : Multiplicative (UnitClasses DescentField) => classNorm a.toAdd
    N (descentCoordinates q descentFirst).1 = 0 ∧
    N (descentCoordinates q descentFirst).2 = 0 ∧
    N (descentCoordinates q descentSecond).1 = 0 ∧
    N (descentCoordinates q descentSecond).2 = 0 := by
  dsimp only
  rw [descentFirstCoordinates, descentSecondCoordinates _ unitClasses_expTwo]
  have h := classNorm_unit thetaUnit thetaNorms.1
  have k := classNorm_unit thetaMinusOneUnit thetaNorms.2
  refine ⟨h,k,k,?_⟩
  change classNorm ((unitProjection DescentField thetaUnit).toAdd +
    (unitProjection DescentField thetaMinusOneUnit).toAdd) = 0
  rw [map_add,h,k,zero_add]

variable [DecidableEq DescentField]

theorem ellipticPointNorms (P : (descentCurve DescentField).Point)
    (hp : P = ellipticFirst ∨ P = ellipticSecond) :
    classNorm (kummerFirst DescentField P) = 0 ∧
    classNorm (kummerSecond DescentField P) = 0 := by
  rcases hp with rfl | rfl
  · rw [ellipticFirst, kummerFirst_open, kummerSecond_open]
    exact ⟨pointNorms.1, pointNorms.2.1⟩
  · rw [ellipticSecond, kummerFirst_open, kummerSecond_open]
    exact pointNorms.2.2

theorem ellipticTraceZero [DecidableEq ℚ_[2]]
    (T : (descentCurve DescentField).Point →+ ModTwo (descentCurve ℚ_[2]).Point)
    (res : UnitClasses ℚ →+ UnitClasses ℚ_[2])
    (hf : ∀ P, kummerFirstModTwo ℚ_[2] (T P) = res (classNorm (kummerFirst DescentField P)))
    (hs : ∀ P, kummerSecondModTwo ℚ_[2] (T P) = res (classNorm (kummerSecond DescentField P)))
    (P : (descentCurve DescentField).Point) (hp : P = ellipticFirst ∨ P = ellipticSecond) :
    T P = 0 := by
  obtain ⟨hx,hy⟩ := ellipticPointNorms P hp
  apply kummerJointInjective ℚ_[2]
  rw [map_zero]
  change (kummerFirstModTwo ℚ_[2] (T P), kummerSecondModTwo ℚ_[2] (T P)) = (0,0)
  rw [hf, hs, hx, hy, map_zero]

end
end Q484.Curve
