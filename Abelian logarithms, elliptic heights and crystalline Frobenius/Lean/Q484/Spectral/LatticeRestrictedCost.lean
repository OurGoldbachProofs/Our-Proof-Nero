import Q484.Spectral.LatticeTransportCost
import Q484.Tensor.LatticeProfileRestriction
namespace Q484.Spectral
noncomputable section
open Real Finset
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ) (l u : ℝ) (w : latticeDraw c seq)
  (p : GridProfile r R l u) (H : OrdinarySystem ↥(latticeLocations P))
  (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t loss : (Fin r → Fin R) → ℝ)
  {a M A L C δ : ℝ}

set_option maxHeartbeats 1400000 in
theorem latticeRestrictedCost
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L) (hscale : 0 ≤ a)
    (scale : ∀ o, t o ∈ Set.Icc (0:ℝ) L)
    (hE : E ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) E ≤ A)
    (hZ : Z ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) Z ≤ M)
    (hG : G ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) G ≤ A)
    (hs : ∑ o, loss o ≤ (R : ℝ)^(r+2) * (C*δ))
    (move : ∀ o, latticeCellBlock c E Z G l u p o ≠ 0 →
      a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P)
        (latticeCellBlock c E Z G l u p o)) / log 2) ≤
        sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R + loss o)
    (hn : latticeProfileTensor c seq e E Z G l u w p ≠ 0) :
    gridMatrixCost (latticeLocatedEquiv c) H a (latticeProfileTensor c seq e E Z G l u w p) ≤
      gridAllowance r R M A L l u C δ p := by
  exact latticeTransportCost c seq e E Z G l u w p H Q t loss hR hM ha hL hscale scale
    hE hZ hG hs move (Q484.Tensor.latticeProfileRestriction c seq e E Z G l u w p H) hn

end
end Q484.Spectral
