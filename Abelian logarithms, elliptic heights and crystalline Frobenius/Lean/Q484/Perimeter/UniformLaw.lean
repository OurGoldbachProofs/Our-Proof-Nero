import Q484.Spectral.TargetNetwork
import Q484.Spectral.TargetGeometry

namespace Q484.Perimeter
open Q484.Spectral Q484.Tensor Real MeasureTheory
open scoped Classical
noncomputable section

/- The uniform bound in B.1 needs only the finite terminal flux law and
extension. The isometric limit in the probe argument is unnecessary. -/
set_option maxHeartbeats 2200000 in
theorem uniform_network_law (targets : Set ImageTarget)
    (ord : ∀ T ∈ targets, T.ordinary) (ext : ∀ T ∈ targets, T.extension)
    (terminal : fixedTerminalFlux targets) :
    ProbeNetworkLaw (targetImages targets) := by
  let ok := targetImages targets
  have geom := targetGeometry targets ord
  have flux : terminalFluxLaw (targetImages targets) :=
    terminalFluxOfLegs _ (chamberLegFlux_of_terminal targets ord ext terminal)
  have zero (f : ProbeImage) (hf : ok f) (S : Type) [Fintype S] (x : S → ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] : f.cost S x D 0 = 0 := by
    obtain ⟨T,hT,a,p,h⟩ := hf
    rw [h.value, (ord T hT).zero, mul_zero]
  have collapse (f : ProbeImage) (hf : ok f) (S : Type) [Fintype S] (o : ℝ × ℝ)
      (D : S → Type) [∀ i, Fintype (D i)] (V : (∀ i, D i) → ℂ) (hV : V ≠ 0) :
      f.cost S (fun _ => o) D V = 0 := by
    obtain ⟨T,hT,a,p,h⟩ := hf
    rw [h.value]
    change a * T.cost S (fun _ => p o) D V = 0
    rw [(ord T hT).collapse S (p o) D V hV, mul_zero]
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
      (fun f hf => geom.normal f hf S y) (fun f hf => zero f hf S y)
      (flux U x origin i hδ ⟨tripleJoin_sites s n idx P hs,hx,hmem,hmax⟩ hi
        (tripleJoin_dimensions s n idx P hm))
  · intro R hR K d hd
    obtain ⟨f,hf,normal⟩ := hd
    letI := latticeLocations_nontrivial (U R) hR
    obtain ⟨H,a,ha⟩ := geom.normal f hf _ (latticePhysical (U R) x origin)
    refine ⟨f,H,a,ha,normal,?_,fun z => geom.tile f hf x origin z hR⟩
    exact (probeMeshScale f y origin normal
      (collapse f hf S origin _ _ (fullDiagonal_ne_zero _ _))).trans (le_max_right 0 T)

end
end Q484.Perimeter

