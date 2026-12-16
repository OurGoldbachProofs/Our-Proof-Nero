import Q473Plus.Exact.DualReduction
import Q473Plus.Exact.ActualRadical
namespace Q473Plus.Exact
open Matrix Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Variety Q473.Fields
variable {p : ℕ} [Fact p.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (H : Subgroup (Matrix.GeneralLinearGroup N ℤ_[p]))

noncomputable def rationalAction : H →* Module.End ℚ_[p] (N → ℚ_[p]) where
  toFun g := Matrix.toLin' ((algebraMap ℤ_[p] ℚ_[p]).mapMatrix g.val.val)
  map_one' := by rw [Subgroup.coe_one,Units.val_one,map_one]; ext x; simp
  map_mul' g h := by
    simp only [Subgroup.coe_mul,Units.val_mul,map_mul]
    exact Matrix.toLin'_mul _ _

theorem dual_tate (h : CompletelyReducible (rationalAction H)) :
    CompletelyReducible (transposeDual H) := by
  refine dual_reduction _ _ (dotProductEquiv ℚ_[p] N) ?_ h
  intro g x y
  change (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (g⁻¹).val.val)ᵀ *ᵥ x) ⬝ᵥ y =
    x ⬝ᵥ (((algebraMap ℤ_[p] ℚ_[p]).mapMatrix (g⁻¹).val.val) *ᵥ y)
  rw [mulVec_transpose,dotProduct_mulVec]

def TateSemisimplicity : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (l : ℕ) [Fact l.Prime] {I : Type} [Fintype I] [DecidableEq I]
    (C : LayerCoordinates l I A.Points),
    CompletelyReducible (rationalAction (LayerCoordinates.representation (Gal K) C).range)

theorem dual_of_faltings (h : TateSemisimplicity) : DualTateSemisimplicity := by
  intro K _ _ A l _ I _ _ C
  exact dual_tate _ (h A l C)
end Q473Plus.Exact
