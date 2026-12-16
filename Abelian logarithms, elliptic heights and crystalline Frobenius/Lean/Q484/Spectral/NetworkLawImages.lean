import Q484.Spectral.ProbeActualTest
import Q484.Spectral.ProbeMeshScale
import Q484.Spectral.MeshImageFlux
import Q484.Spectral.MeshChamberSupport
import Q484.Spectral.SweepMeshNonempty
import Q484.Spectral.LatticeLocationsNontrivial
import Q484.Tensor.ProbeNetworkLaw
import Q484.Tensor.ProbeTripleDirection

namespace Q484.Spectral
open Q484.Tensor Real MeasureTheory
open scoped Classical
noncomputable section

structure ImageGeometry (ok : ProbeImage → Prop) : Prop where
  normal : ∀ (f : ProbeImage), ok f → ∀ (S : Type) [Fintype S] [Nontrivial S]
    (x : S → ℝ × ℝ), ∃ Q t, ProbeNormal f.cost x Q t
  wire : ∀ (f : ProbeImage), ok f → ∀ {r : ℕ} (x : Fin r → ℝ × ℝ)
    (i j : Fin r), i ≠ j →
      f.cost (Fin r) x (fun u => u ∈ ({i,j} : Finset (Fin r)) → ZMod 2)
        (fullDiagonal (({i,j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) =
          f.metric (x i) (x j)
  tile : ∀ f, ok f → ∀ {r R : ℕ} (x : Fin r → ℝ × ℝ) (o : ℝ × ℝ)
    (y : Fin r → Fin R) (hR : 0 < R), ok (f.tile x o y hR)

def terminalFluxLaw (ok : ProbeImage → Prop) : Prop :=
  ∀ {r : ℕ} [Nontrivial (Fin r)] {J : Type} [Fintype J]
    (P : ∀ R, J → FixedPorts r R) (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
    (i : J → Bool × ℝ → Fin r) {δ : ℝ} (hδ : 0 < δ),
    MeshChamberData P x direction i → (∀ e, Measurable (i e)) →
    (∀ R j, (P R j).m = (P 0 j).m) → MeshImageFlux ok P x origin i hδ

set_option maxHeartbeats 2200000 in
theorem networkLawOfImages {Γ : Type*} {Δ : Set (ℝ × ℝ) → ℝ}
    (ok : ProbeImage → Prop) (G : Γ → WholePlane Δ)
    (laws : ProbeImageAxioms ok G) (geom : ImageGeometry ok)
    (flux : terminalFluxLaw ok) : ProbeNetworkLaw ok := by
  refine ⟨geom.normal, geom.wire, ?_⟩
  intro r _ J _ P x origin s n idx hx hs hm _ δ hδ U
  let S := ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ)
  letI : Nontrivial S := sweepMesh_nontrivial_of_injective x origin hx hδ
  let y : S → ℝ × ℝ := Subtype.val
  let T := ∑ i : S, cartesianLength origin (y i) *
    (log (Fintype.card (i ∈ (Set.univ : Set S) → ZMod 2)) / log 2)
  refine ⟨max 0 T, terminalImage ok y, le_max_left _ _, ?_, ?_⟩
  · intro i hi hmem hmax
    exact meshBoundaryFlux_of_image ok U x origin i hδ
      (fun f hf => geom.normal f hf S y) (fun f hf => laws.zero f hf S y)
      (flux U x origin i hδ ⟨tripleJoin_sites s n idx P hs,hx,hmem,hmax⟩ hi
        (tripleJoin_dimensions s n idx P hm))
  · intro R hR K d hd
    obtain ⟨f,hf,normal⟩ := hd
    letI := latticeLocations_nontrivial (U R) hR
    obtain ⟨H,a,ha⟩ := geom.normal f hf _ (latticePhysical (U R) x origin)
    refine ⟨f,H,a,ha,normal,?_,fun z => geom.tile f hf x origin z hR⟩
    exact (probeMeshScale f y origin normal
      (laws.collapse f hf S origin _ _ (fullDiagonal_ne_zero _ _))).trans (le_max_right 0 T)

end
end Q484.Spectral
