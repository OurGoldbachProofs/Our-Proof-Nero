import Q484.Tensor.ProbeTestedSample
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
set_option maxHeartbeats 3800000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {r R : ℕ} {J : Type} [Fintype J]
  {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) 
  (E Z G : CellArray c ℝ)

theorem probeNormalizedSample [ProbeMeshInput] {F : Type*} (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
    (d : PortChoice (triplePorts R s n idx) g) (dist : (ℝ × ℝ) → (ℝ × ℝ) → ℝ)
    (ok : F → Prop) (m : F → (ℝ × ℝ) → (ℝ × ℝ) → ℝ) (vZ vE vG vJ : F → ℝ)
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
      let D := probeWeight s n dist - probeWeight s n (m f)
      0 ≤ D ∧ vZ f ≤ M + D ∧ vE f ≤ A + D ∧ vG f ≤ A + D ∧ vJ f ≤ L + D)
    (lift : ∀ K d₀, admissible K d₀ →
      let P' := Sum.elim P (triplePorts R s n idx)
      let snap := latticeMeshMap P' x origin hR hδ
      ∃ (cost : ProbeGlobalCost) (H : OrdinarySystem ↥(latticeLocations P'))
        (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
        (t : (Fin r → Fin R) → ℝ) (a : ℝ)
        (Q₀ : (Fin r → Fin R) → OrdinarySystem ↥I)
        (t₀ : (Fin r → Fin R) → ℝ) (f : (Fin r → Fin R) → F),
        ProbeMovementLaw cost ∧
        ProbeNormal cost (latticePhysical P' x origin) H a ∧
        ProbeNormal cost (fun y : ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) => y.val) K d₀ ∧
        d₀ ≤ T ∧
        (∀ o, ProbeNormal (probeLocalCost cost R (probeShift x origin o)) x (Q o) (t o)) ∧
        (∀ o, ProbeNormal (probeLocalCost cost R (probeShift x origin o))
          (fun i : ↥I => x i.val) (Q₀ o) (t₀ o)) ∧
        (∀ o, ok (f o)) ∧
        (∀ o, ∀ x ∈ s, ∀ y ∈ s, 0 ≤ m (f o) x y) ∧ (∀ o, ∀ x ∈ s, m (f o) x x = 0) ∧
        (∀ o, t₀ o ≤ vJ (f o)) ∧
        (E ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) E ≤ vE (f o)) ∧
        (Z ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) Z ≤ vZ (f o)) ∧
        (G ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) G ≤ vG (f o)) ∧
        (∀ o (x y : ↥s), x ≠ y →
          t o * (log ((Q o).value (fun i => i ∈ ({idx x,idx y} : Finset (Fin r)) → ZMod 2)
            (fullDiagonal (({idx x,idx y} : Finset (Fin r)) : Set (Fin r)) (ZMod 2))) / log 2) =
              m (f o) x.val y.val) )
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, (((Sum.elim P (triplePorts R s n idx)) a).sites.card : ℝ) * r * ((Sum.elim P (triplePorts R s n idx)) a).m) R *
      (↑(R^(r+2) : ℕ) : ℝ)) :
    let P' := Sum.elim P (triplePorts R s n idx)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P' a).sites.card : ℝ) * r * (P' a).m) R
    MeshBoundarySample P' (latticeMeshMap P' x origin hR hδ) admissible (R^(r+2))
      (b * (R*R^(r+2))) rate (gridUniformCost r R (M+3*probeWeight s n dist) (A-M) L l u
        (2 * ∑ j, ((P' j).sites.card : ℝ) * r * (P' j).m) δ T) := by
  intro P' rate
  refine probeTestedSample c E Z G s n idx d dist ok m vZ vE vG vJ split b q ε l u
    he hq hu hl hZ hG x origin hR hδ M A L T hl0 hu0 admissible I hs hM ha hL test ?_ hpos
  intro K d₀ hadm
  obtain ⟨cost,H,Q,t,a,Q₀,t₀,f,move,source,target,hd,tile,small,hok,hnon,hdiag,ht,hE,hZ',hG',wire⟩ :=
    lift K d₀ hadm
  refine ⟨H,Q,t,a,Q₀,t₀,f,source.nonneg,⟨target.nonneg,hd⟩,hok,hnon,hdiag,
    (fun o => ⟨(small o).nonneg,ht o⟩),(fun o => (tile o).support (small o)),hE,hZ',hG',wire,
    probeTravel P' x origin hR hδ H a K d₀ Q t cost move source target tile⟩

end
end Q484.Tensor

