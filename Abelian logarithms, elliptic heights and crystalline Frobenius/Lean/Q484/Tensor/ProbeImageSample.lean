import Q484.Tensor.ProbeNormalizedSample
import Q484.Tensor.ProbeImage
import Q484.Tensor.ProbeNormalSupport
import Q484.Tensor.ProbeMeshInput
import Q484.Tensor.ProbeTripleCost
import Q484.Tensor.ProbeFour
import Q484.Spectral.LatticeProbeCertificate
import Q484.Spectral.MeshBoundarySample
import Q484.Tensor.ProbeFrob
import Q484.Spectral.LatticeProbeSelected
namespace Q484.Tensor
open Q484.Spectral Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 480000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {r R : ℕ} {J : Type} [Fintype J]
  {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) 
  (E Z G : CellArray c ℝ)

theorem probeImageSample [ProbeMeshInput] (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
    (d : PortChoice (triplePorts R s n idx) g) 
    (ok : ProbeImage → Prop) (vZ vE vG vJ : ProbeImage → ℝ)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (b q : ℕ) (ε l u : ℝ) 
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M A L T : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop)
    (I : Set (Fin r)) [Fintype ↥I] (hs : ∀ j, ∀ s ∈ (P j).sites, s ∈ I)
    (hM : 0 ≤ M) (ha : M ≤ A) (hL : 0 ≤ L)
    (test : ∀ f, ok f →
      let D := probeWeight s n cartesianLength - probeWeight s n f.metric
      0 ≤ D ∧ vZ f ≤ M + D ∧ vE f ≤ A + D ∧ vG f ≤ A + D ∧ vJ f ≤ L + D)
    (extend : ∀ K d₀, admissible K d₀ →
      let P' := Sum.elim P (triplePorts R s n idx)
      ∃ C : ProbeImage, ∃ H a, ProbeNormal C.cost (latticePhysical P' x origin) H a ∧
        ProbeNormal C.cost (fun y : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) => y.val) K d₀ ∧
        d₀ ≤ T ∧ ∀ o : Fin r → Fin R, ok (C.tile x origin o hR))
    (normal : ∀ f, ok f → ∃ Q t, ProbeNormal f.cost x Q t)
    (small : ∀ f, ok f → ∃ Q t, ProbeNormal f.cost (fun i : ↥I => x i.val) Q t ∧ t ≤ vJ f)
    (read : ∀ f, ok f → ∀ Q t, ProbeNormal f.cost x Q t →
      (E ≠ 0 → latticeCellCost c Q t E ≤ vE f) ∧
      (Z ≠ 0 → latticeCellCost c Q t Z ≤ vZ f) ∧
      (G ≠ 0 → latticeCellCost c Q t G ≤ vG f) ∧
      ∀ x y : ↥s, x ≠ y →
        t * (log (Q.value (fun i => i ∈ ({idx x,idx y} : Finset (Fin r)) → ZMod 2)
          (fullDiagonal (({idx x,idx y} : Finset (Fin r)) : Set (Fin r)) (ZMod 2))) / log 2) =
            f.metric x.val y.val)
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, (((Sum.elim P (triplePorts R s n idx)) a).sites.card : ℝ) * r * ((Sum.elim P (triplePorts R s n idx)) a).m) R *
      (↑(R^(r+2) : ℕ) : ℝ)) :
    let P' := Sum.elim P (triplePorts R s n idx)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P' a).sites.card : ℝ) * r * (P' a).m) R
    MeshBoundarySample P' (latticeMeshMap P' x origin hR hδ) admissible (R^(r+2))
      (b * (R*R^(r+2))) rate (gridUniformCost r R (M+3*probeWeight s n cartesianLength) (A-M) L l u
        (2 * ∑ j, ((P' j).sites.card : ℝ) * r * (P' j).m) δ T) := by
  intro P' rate
  refine probeNormalizedSample c E Z G s n idx d cartesianLength ok ProbeImage.metric
    vZ vE vG vJ split b q ε l u he hq hu hl hZ hG x origin hR hδ M A L T hl0 hu0
    admissible I hs hM ha hL test ?_ hpos
  intro K d₀ hadm
  obtain ⟨C,H,a,source,target,hd,hok⟩ := extend K d₀ hadm
  let f := fun o : Fin r → Fin R => C.tile x origin o hR
  choose Q t h using fun o => normal (f o) (hok o)
  choose Q₀ t₀ h₀ ht using fun o => small (f o) (hok o)
  have hv := fun o => read (f o) (hok o) (Q o) (t o) (h o)
  exact ⟨C.cost,H,Q,t,a,Q₀,t₀,f,C.move,source,target,hd,h,h₀,hok,
    (fun o i _ j _ => (f o).nonneg i j),(fun o i _ => (f o).self i),ht,
    (fun hn o => (hv o).1 hn),(fun hn o => (hv o).2.1 hn),
    (fun hn o => (hv o).2.2.1 hn),(fun o => (hv o).2.2.2)⟩

end
end Q484.Tensor



