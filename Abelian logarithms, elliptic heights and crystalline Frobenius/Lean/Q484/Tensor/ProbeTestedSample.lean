import Q484.Tensor.ProbeTravel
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

theorem probeTestedSample [ProbeMeshInput] {F : Type*} (s : Finset (ℝ × ℝ)) (n : ℕ) (idx : ↥s ↪ Fin r)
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
      ∃ (H : OrdinarySystem ↥(latticeLocations P'))
        (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
        (t : (Fin r → Fin R) → ℝ) (a : ℝ)
        (Q₀ : (Fin r → Fin R) → OrdinarySystem ↥I)
        (t₀ : (Fin r → Fin R) → ℝ) (f : (Fin r → Fin R) → F), 0 ≤ a ∧ d₀ ∈ Set.Icc (0:ℝ) T ∧
        (∀ o, ok (f o)) ∧
        (∀ o, ∀ x ∈ s, ∀ y ∈ s, 0 ≤ m (f o) x y) ∧ (∀ o, ∀ x ∈ s, m (f o) x x = 0) ∧
        (∀ o, 0 ≤ t₀ o ∧ t₀ o ≤ vJ (f o)) ∧
        (∀ o (Y : ↥I → Type) [∀ i, Fintype (Y i)] (X : (∀ i, Y i) → ℂ),
      t o * (log ((Q o).placed (fun i : ↥I => i.val) Y X) / log 2) =
        t₀ o * (log ((Q₀ o).value Y X) / log 2)) ∧
        (E ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) E ≤ vE (f o)) ∧
        (Z ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) Z ≤ vZ (f o)) ∧
        (G ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) G ≤ vG (f o)) ∧
        (∀ o (x y : ↥s), x ≠ y →
          t o * (log ((Q o).value (fun i => i ∈ ({idx x,idx y} : Finset (Fin r)) → ZMod 2)
            (fullDiagonal (({idx x,idx y} : Finset (Fin r)) : Set (Fin r)) (ZMod 2))) / log 2) =
              m (f o) x.val y.val) ∧
            ProbeTravel P' x origin hR hδ H a K d₀ Q t )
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
  refine ProbeMeshInput.sample c d E Z G split b q ε l u he hq hu hl hZ hG x origin hR hδ
    M (probeWeight s n dist) A L T hl0 hu0 admissible I hs hM ha hL ?_ hpos
  intro K d₀ hadm
  obtain ⟨H,Q,t,a,Q₀,t₀,f,hscale,hd,hok,hnon,hdiag,ht,support,hE,hZ',hG',wire,travel⟩ :=
    lift K d₀ hadm
  have hv := fun o => test (f o) (hok o)
  refine ⟨H,Q,t,a,Q₀,t₀,(fun o => probeWeight s n dist - probeWeight s n (m (f o))),
    (fun o => probeWeight s n (m (f o))),hscale,hd,(fun o => (hv o).1),(fun _ => rfl),?_,
    (fun o => ⟨(ht o).1,(ht o).2.trans (hv o).2.2.2.2⟩),support,
    (fun h o => (hE h o).trans (hv o).2.2.1),(fun h o => (hZ' h o).trans (hv o).2.1),
    (fun h o => (hG' h o).trans (hv o).2.2.2.1),?_,travel⟩
  · intro o
    exact mul_nonneg (Nat.cast_nonneg _) (Finset.sum_nonneg fun x hx =>
      Finset.sum_nonneg fun y hy => hnon o x hx y hy)
  · intro o
    refine le_of_eq (Eq.trans (probeDiagonalCost d (Q o) (t o)) ?_)
    rw [← triple_wire_sum s n (m (f o)) (hdiag o)]
    refine Finset.sum_congr ?_ fun j _ => wire o _ _ j.2.2.property
    exact congrArg (fun a => @Finset.univ (Fin 3 × ProbeWire s n) a) (Subsingleton.elim _ _)

end
end Q484.Tensor
