import Q484.Spectral.LatticeBlockCost
import Q484.Tensor.LatticeProfileRestriction
import Q484.Spectral.LatticeMeshAllowance
import Q484.Spectral.LatticeMeshProjection
import Q484.Spectral.LatticeMeshTransport
import Q484.Spectral.LatticeBlockRescale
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
  (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ)
  {a M A L δ : ℝ}

set_option maxHeartbeats 2600000 in
theorem latticeProbeSnapped
    (hR : 0 < R) (hscale : 0 ≤ a)
    (cells : ∑ o, sweepCellValue p Q (latticeSiteAlphabet P)
      (latticeCellFamily c E Z G) t o / R ≤ gridAllowance r R M A L l u 0 0 p)
    (rescale : ∀ o (B : (∀ s, latticeBlockAlphabet P s) → ℂ), B ≠ 0 →
      a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
        t o * (log ((Q o).value (latticeBlockAlphabet P) B) / log 2) / R)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hδ : 0 < δ)
    (K : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ)) (b : ℝ)
    (move : ∀ V : (∀ y, latticeBoundaryAlphabet P y) → ℂ, V ≠ 0 →
      b * (log (K.placed (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) V) /
        log 2) ≤ a * (log (H.value (latticeBoundaryAlphabet P) V) / log 2) +
          latticeMeshLoss P x origin hR hδ)
    (hn : latticeProfileTensor c seq e E Z G l u w p ≠ 0) :
    gridMatrixCost (latticeMeshEquiv c (latticeMeshMap P x origin hR hδ)) K b
      (latticeProfileTensor c seq e E Z G l u w p) ≤ gridAllowance r R M A L l u
        (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ p := by
  refine latticeMeshTransport c p H (latticeProfileTensor c seq e E Z G l u w p)
    x origin hR hδ K b move hn ?_
  have hne := (gridReindex_ne_zero (latticeLocatedEquiv c) _).mpr hn
  have h := latticeBlockCost c E Z G l u p (latticeLocation P) H (latticeBoundaryAlphabet P)
    (gridReindex (latticeLocatedEquiv c) (latticeProfileTensor c seq e E Z G l u w p))
    a (fun o => sweepCellValue p Q (latticeSiteAlphabet P)
      (latticeCellFamily c E Z G) t o / R) hscale hne (fun x => (inferInstance : Fintype (∀ o, incidenceBasis (latticeLocation P o) (latticeBlockAlphabet P) x)))
      (Q484.Tensor.latticeProfileRestriction c seq e E Z G l u w p H)
      (latticeBlockRescale c E Z G l u p H Q t rescale)
  exact h.trans cells

end
end Q484.Spectral




