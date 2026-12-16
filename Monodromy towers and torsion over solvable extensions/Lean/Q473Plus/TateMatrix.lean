import Q473Plus.IntegralMap

namespace Q473Plus
open Q473.PrimeBridge

variable {p : ℕ} [Fact p.Prime] {I J X Y : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]

noncomputable def tateMatrix (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) : Matrix J I ℤ_[p] := LinearMap.toMatrix' (integralMap E F f)

theorem tateMatrix_mul (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (u : Y →+ X) (h : ∀ x, u (f x) = p • x) :
    tateMatrix F E u * tateMatrix E F f = (p : ℤ_[p]) • (1 : Matrix I I ℤ_[p]) := by
  unfold tateMatrix
  rw [← LinearMap.toMatrix'_comp,integralMap_comp E F f u h,map_smul,LinearMap.toMatrix'_id]

theorem tateMatrix_transpose (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (u : Y →+ X) (h : ∀ y, f (u y) = p • y) (v : J → ℤ_[p]) :
    (tateMatrix F E u).transpose.mulVec ((tateMatrix E F f).transpose.mulVec v) = p • v := by
  rw [Matrix.mulVec_mulVec,← Matrix.transpose_mul,tateMatrix_mul F E u f h,
    Matrix.transpose_smul,Matrix.transpose_one,Matrix.smul_mulVec,Matrix.one_mulVec,
    Nat.cast_smul_eq_nsmul]

end Q473Plus
