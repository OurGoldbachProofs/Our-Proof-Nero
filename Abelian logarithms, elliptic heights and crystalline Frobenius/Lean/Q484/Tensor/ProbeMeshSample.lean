import Q484.Tensor.ProbeTravel
import Q484.Tensor.ProbeCosts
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
set_option maxHeartbeats 520000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

variable {r R : ℕ} {J B : Type} [Fintype J] [Fintype B]
  {P : J → FixedPorts r R} {U : B → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice U g)
  (E Z G : CellArray c ℝ)

local instance : DecidableEq (J ⊕ B) := fun _ _ => Classical.propDecidable _

theorem probeMeshSample
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (b q : ℕ) (ε l u : ℝ) 
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M W A L T : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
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
            ProbeTravel P' x origin hR hδ H a K d₀ Q t )
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, (((Sum.elim P U) a).sites.card : ℝ) * r * ((Sum.elim P U) a).m) R *
      (↑(R^(r+2) : ℕ) : ℝ)) :
    let P' := Sum.elim P U
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P' a).sites.card : ℝ) * r * (P' a).m) R
    MeshBoundarySample P' (latticeMeshMap P' x origin hR hδ) admissible (R^(r+2))
      (b * (R*R^(r+2))) rate (gridUniformCost r R (M+3*W) (A-M) L l u
        (2 * ∑ j, ((P' j).sites.card : ℝ) * r * (P' j).m) δ T) := by
  intro P' rate
  exact latticeProbeSampleOfCosts (probeJoin c d)
    (probeLift c d E) (probeLift c d Z) (probeLift c d G)
    (probeLift_split c d E Z G split) b q ε l u ((probeRelativeError c d E).trans he)
    hq hu hl (probeLift_Z c d Z b hZ) (probeLift_G c d G q hG) x origin hR hδ M W A L T hl0 hu0
    admissible (probeCosts c d E Z G l u x origin hR hδ M W A L T admissible I hs hM ha hL lift) hpos

end
end Q484.Tensor

