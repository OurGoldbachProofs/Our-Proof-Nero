import Q484.Tensor.ProbeImageSample
import Q484.Tensor.ProbeNormalSelector
import Q484.Tensor.ProbeNormalRead
namespace Q484.Tensor
open Q484.Spectral Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {r R : ℕ} {J : Type} [Fintype J]
  {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) 
  (E Z G : CellArray c ℝ)

theorem probeReadSample [ProbeMeshInput] (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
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
    [Nonempty ↥I]
    (small : ∀ f, ok f → ∃ Q t, ProbeNormal f.cost (fun i : ↥I => x i.val) Q t)
    (sel : ∀ f, ok f → f.cost ↥I (fun i => x i.val)
      (fun i => i ∈ (Set.univ : Set ↥I) → ZMod 2) (fullDiagonal Set.univ (ZMod 2)) = vJ f)
    (read : ∀ f, ok f →
      (E ≠ 0 → f.cost (Fin r) x (latticeSiteAlphabet P) (latticeCellArray c E) ≤ vE f) ∧
      (Z ≠ 0 → f.cost (Fin r) x (latticeSiteAlphabet P) (latticeCellArray c Z) ≤ vZ f) ∧
      (G ≠ 0 → f.cost (Fin r) x (latticeSiteAlphabet P) (latticeCellArray c G) ≤ vG f) ∧
      ∀ i j : ↥s, i ≠ j →
        f.cost (Fin r) x (fun u => u ∈ ({idx i,idx j} : Finset (Fin r)) → ZMod 2)
          (fullDiagonal (({idx i,idx j} : Finset (Fin r)) : Set (Fin r)) (ZMod 2)) =
            f.metric i.val j.val)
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
  refine probeImageSample c E Z G s n idx d ok vZ vE vG vJ split b q ε l u he hq hu hl hZ hG
    x origin hR hδ M A L T hl0 hu0 admissible I hs hM ha hL test extend normal ?_ ?_ hpos
  · intro f hf
    obtain ⟨Q,t,hn⟩ := small f hf
    exact ⟨Q,t,hn,(hn.selector (sel f hf)).le⟩
  · intro f hf Q t hn
    have v := read f hf
    exact ⟨fun h => (hn.cell_read c E h).le.trans (v.1 h),
      fun h => (hn.cell_read c Z h).le.trans (v.2.1 h),
      fun h => (hn.cell_read c G h).le.trans (v.2.2.1 h),
      fun i j h => (hn.diagonal_read {idx i,idx j}).trans (v.2.2.2 i j h)⟩

end
end Q484.Tensor


