import Q484.Spectral.LatticeLocalProduct
import Q484.Spectral.LatticeBoundaryGates
import Q484.Spectral.LatticeSigns
import Q484.Spectral.LatticeMaskedSum
import Q484.Spectral.SweepEdgeProduct

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private theorem edgeSum {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (u : I ≃ J × K) (F : I → ℂ) (G : J → K → ℂ)
    (h : ∀ i, F i = G (u i).1 (u i).2) :
    ∑ i, F i = ∑ j, ∑ k, G j k := by
  rw [Finset.sum_congr rfl (fun i _ => h i)]
  exact (u.sum_comp (fun p => G p.1 p.2)).trans (Fintype.sum_prod_type _)

variable {r R n N : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 1400000 in
theorem latticeIdentity (s : Finset (Fin (R*N))) (w : latticeDraw c seq) :
    latticeSweepValue c seq ord e (fun x y => (E x y : ℂ)) s w =
      latticeMatrix (chamberPorts P c) (latticeDrawShuffle c seq) (latticeSignBits c seq)
        (fun _ => latticeSample (K := ℝ) c e E) (fun _ => latticeSample (K := ℝ) c e Z)
        (fun _ => latticeSample (K := ℝ) c e G) s w := by
  funext x y
  refine Eq.trans (sweepEdgeProduct c seq ord (latticeMaskedVertex c seq e
    (fun x y => (E x y : ℂ)) s) w ((latticeFrontierOutputs c seq ord).symm x)
      ((latticeFrontierInputs c seq ord).symm y)) ?_
  refine Eq.trans ?_ (latticeMaskedSum (chamberPorts P c) (latticeDrawShuffle c seq)
    (latticeSignBits c seq) (fun _ => latticeSample (K := ℝ) c e E)
    (fun _ => latticeSample (K := ℝ) c e Z) (fun _ => latticeSample (K := ℝ) c e G)
    s w x y).symm
  refine edgeSum (latticeEdgeWords P c (latticeCellPerm c seq w)) _ _ fun f => ?_
  let z := latticeEdgeWords P c (latticeCellPerm c seq w) f
  let input := readFree (chamberPorts P c) z.2
  rw [latticeOutputGate c seq ord w f x, latticeInputGate c seq ord w f y,
    latticeSignBits_product c seq w f input]
  have hprod := latticeLocalProduct c seq e E Z G split s w f input
  unfold latticeLocalValue at hprod
  rw [hprod]
  unfold latticeReducedCoeff
  ac_rfl

end
end Q484.Spectral
