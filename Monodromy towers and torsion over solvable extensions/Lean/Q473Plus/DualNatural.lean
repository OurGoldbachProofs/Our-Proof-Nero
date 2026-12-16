import Q473Plus.TateNatural

namespace Q473Plus
open Q473.PrimeBridge Q473.DepthBridge Matrix

variable {p : ℕ} [Fact p.Prime] {I J X Y G : Type*} [AddCommGroup X] [AddCommGroup Y]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    [Group G] [DistribMulAction G X] [DistribMulAction G Y]

theorem dual_natural (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (g : G) (comm : ∀ x, f (g • x) = g • f x) (v : J → ℤ_[p]) :
    tatePull E F f ((LayerCoordinates.representation G F g).val.transpose.mulVec v) =
      (LayerCoordinates.representation G E g).val.transpose.mulVec (tatePull E F f v) := by
  change (tateMatrix E F f).transpose.mulVec _ =
    (LayerCoordinates.representation G E g).val.transpose.mulVec ((tateMatrix E F f).transpose.mulVec v)
  rw [mulVec_mulVec,mulVec_mulVec,← transpose_mul,← transpose_mul,matrix_natural E F f g comm]

theorem tatePull_injective (E : LayerCoordinates p I X) (F : LayerCoordinates p J Y)
    (f : X →+ Y) (u : Y →+ X) (fu : ∀ y, f (u y) = p • y) :
    Function.Injective (tatePull E F f) := by
  intro v w e
  have h := congrArg (tatePull F E u) e
  have eq (x) : tatePull F E u (tatePull E F f x) = p • x :=
    tateMatrix_transpose E F f u fu x
  rw [eq,eq] at h
  funext i
  have hi := congrFun h i
  simp only [Pi.smul_apply,nsmul_eq_mul] at hi
  exact mul_left_cancel₀ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero) hi

end Q473Plus
