import Q473Plus.Fixed
import Q473Plus.Exact.TateLevels

noncomputable section
namespace Q473Plus
open Q473.Main Q473.Fields Q473.Variety Q473.DepthBridge Q473.PrimeBridge Exact
variable {K : Type} [Field K] [NumberField K] (A : AbelianVariety K)

def divisionLayers (p n h : ℕ) : AddSubgroup (killedBy A.Points p n) :=
  (torsionOver A (solvableLayer K h)).comap (killedBy A.Points p n).subtype

theorem divisionLayers_eq {p : ℕ} (hp : Nat.Prime p) (n : ℕ) :
    divisionLayers A p n = pointFixed (Gal K) A.Points p n := by
  funext h
  ext x
  constructor
  · intro hx
    exact derived_fixes_point A x.val hx
  · intro hx
    exact ⟨reverse_fixed A h x.val hx, p^n, pow_pos hp.pos _, x.property⟩

def divisionToMatrix {p : ℕ} [hp : Fact p.Prime]
    {N : Type*} [Fintype N] [DecidableEq N] (E : LayerCoordinates p N A.Points)
    (n : ℕ) (hn : 0 < n) :
    FilteredEquiv (divisionLayers A p n)
      (matrixFixed (LayerCoordinates.representation (Gal K) E).range n) := by
  rw [divisionLayers_eq A hp.out]
  exact finiteLayerEquiv (Gal K) E n hn

end Q473Plus
