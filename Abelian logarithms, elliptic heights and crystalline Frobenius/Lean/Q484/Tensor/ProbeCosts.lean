import Q484.Tensor.ProbeSpecificCells
import Q484.Tensor.ProbeTravel
import Q484.Spectral.LatticeProbeCosts
import Q484.Tensor.ProbeSelected
import Q484.Spectral.LatticeProbeSample
import Q484.Spectral.MeshBoundarySample
import Q484.Tensor.ProbeFrob
import Q484.Spectral.LatticeProbeSelected
namespace Q484.Tensor
open Q484.Spectral Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {r R : ℕ} {J B : Type} [Fintype J] [Fintype B]
  {P : J → FixedPorts r R} {U : B → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice U g)
  (E Z G : CellArray c ℝ)

theorem probeCosts (l u : ℝ)
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M W A L T : ℝ) 
    (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop)
    (I : Set (Fin r)) [Fintype ↥I] (hs : ∀ j, ∀ s ∈ (P j).sites, s ∈ I)
    (hM : 0 ≤ M) (ha : M ≤ A) (hL : 0 ≤ L)
    (lift : ∀ K d₀, admissible K d₀ →
      let P' := Sum.elim P U
      let snap := latticeMeshMap P' x origin hR hδ
      ∃ (H : OrdinarySystem ↥(latticeLocations P'))
        (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
        (t : (Fin r → Fin R) → ℝ) (a : ℝ)
        (Q₀ : (Fin r → Fin R) → OrdinarySystem ↥I)
        (t₀ loss H₀ : (Fin r → Fin R) → ℝ), 0 ≤ a ∧ d₀ ∈ Set.Icc (0:ℝ) T ∧
        (∀ o, 0 ≤ loss o) ∧ (∀ o, loss o = W - H₀ o) ∧
        (∀ o, 0 ≤ H₀ o) ∧ (∀ o, t₀ o ∈ Set.Icc (0:ℝ) (L + loss o)) ∧
        (∀ o (Y : ↥I → Type) [∀ i, Fintype (Y i)] (X : (∀ i, Y i) → ℂ),
      t o * (log ((Q o).placed (fun i : ↥I => i.val) Y X) / log 2) =
        t₀ o * (log ((Q₀ o).value Y X) / log 2)) ∧
        (E ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) E ≤ A + loss o) ∧
        (Z ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) Z ≤ M + loss o) ∧
        (G ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) G ≤ A + loss o) ∧
        (∀ o, t o * (log ((Q o).value (latticeSiteAlphabet U) (probeTensor d)) / log 2) ≤ 3*H₀ o) ∧
            ProbeTravel P' x origin hR hδ H a K d₀ Q t ) :
    LatticeProbeCosts (probeJoin c d) (probeLift c d E) (probeLift c d Z) (probeLift c d G)
      l u x origin hR hδ M W A L T admissible := by
  intro K d₀ hadm
  obtain ⟨H,Q,t,a,Q₀,t₀,loss,H₀,v⟩ := lift K d₀ hadm
  refine ⟨H,Q,t,a,v.1,v.2.1,?_,v.2.2.2.2.2.2.2.2.2.2.2⟩
  exact fun p => (probeSpecificCells c d E Z G p I hs Q Q₀ t t₀ loss H₀ M A L W hR hM ha hL
    v.2.2.1 v.2.2.2.1 v.2.2.2.2.1 v.2.2.2.2.2.1 v.2.2.2.2.2.2.1
    v.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.1 v.2.2.2.2.2.2.2.2.2.2.1)

end
end Q484.Tensor









