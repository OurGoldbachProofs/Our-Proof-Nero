import Q473Plus.ActualCoordinates
import Q473Plus.Exact.SimpleCover
import Q473Plus.Exact.RadicalFromFree
namespace Q473Plus.Exact
open Q473.Main Q473.ModelBridge Q473.PrimeBridge Q473.Variety Q473.Fields
variable {g d : ℕ} (analytic : GeometricUniformisation) (p : ℕ) [Fact p.Prime] (i : Member g d)

noncomputable abbrev actualImage :=
  (LayerCoordinates.representation (Gal i.K) (actualCoordinates analytic p i)).range

theorem compact_actual : CompactSpace (actualImage analytic p i) := by
  have ct := LayerCoordinates.continuous_representation (Gal i.K) (actualCoordinates analytic p i)
    (hgroup := inferInstanceAs (IsTopologicalGroup (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K)))
    (fun x => i.variety.point_stabilizer_isOpen x)
  apply isCompact_iff_compactSpace.mp
  letI : CompactSpace (Gal i.K) := inferInstanceAs (CompactSpace (AlgebraicClosure i.K ≃ₐ[i.K] AlgebraicClosure i.K))
  exact isCompact_range ct

def DualTateSemisimplicity : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)
    (l : ℕ) [Fact l.Prime] {N : Type} [Fintype N] [DecidableEq N]
    (C : LayerCoordinates l N A.Points),
    CompletelyReducible (transposeDual (LayerCoordinates.representation (Gal K) C).range)

theorem actual_cover (faltings : DualTateSemisimplicity) :
    (⨆ W : {W // simpleUnder (transposeDual (actualImage analytic p i)) ⊤ W}, W.val) = ⊤ :=
  simple_cover _ (faltings i.variety p (actualCoordinates analytic p i))
end Q473Plus.Exact
