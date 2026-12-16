import Q484.Spectral.LatticeProbeCertificate
import Q484.Spectral.MeshBoundarySample
namespace Q484.Spectral
open Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

private theorem sampleCostChange {S : Type} [Fintype S] (K : OrdinarySystem S)
    (D : S → Type) {f g : ∀ s, Fintype (D s)} (V : (∀ s, D s) → ℂ) (d cost : ℝ)
    (h : d * (log (@OrdinarySystem.value S _ K D f V) / log 2) ≤ cost) :
    d * (log (@OrdinarySystem.value S _ K D g V) / log 2) ≤ cost := by
  cases Subsingleton.elim f g
  exact h

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 3200000 in
theorem latticeProbeSample (b q : ℕ) (ε l u : ℝ) 
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M W A L T : ℝ) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u)
    (admissible : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ) → ℝ → Prop)
    (lift : ∀ K d, admissible K d →
      ∃ (H : OrdinarySystem ↥(latticeLocations P))
        (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
        (t : (Fin r → Fin R) → ℝ) (a : ℝ), 0 ≤ a ∧ d ∈ Set.Icc (0:ℝ) T ∧
            (∀ p : GridProfile r R l u,
              (∑ o, sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R) ≤
                gridAllowance r R (M+3*W) (A-M) L l u 0 0 p) ∧
            (∀ o (B : (∀ s, latticeBlockAlphabet P s) → ℂ), B ≠ 0 →
              a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
                t o * (log ((Q o).value (latticeBlockAlphabet P) B) / log 2) / R) ∧
            (∀ U : (∀ y, latticeBoundaryAlphabet P y) → ℂ, U ≠ 0 →
              d * (log (K.placed (latticeMeshMap P x origin hR hδ) (latticeBoundaryAlphabet P) U) / log 2) ≤
                a * (log (H.value (latticeBoundaryAlphabet P) U) / log 2) +
                  latticeMeshLoss P x origin hR hδ))
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R * (↑(R^(r+2) : ℕ) : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    let snap := latticeMeshMap P x origin hR hδ
    MeshBoundarySample P snap admissible N (b * (R*N)) rate
      (gridUniformCost r R (M+3*W) (A-M) L l u
        (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T) := by
  intro N rate snap
  obtain ⟨Y, V, hn, ternary, proj, errors, upper⟩ :=
    latticeProbeCertificate c E Z G split b q ε l u he hq hu hl hZ hG
      x origin hR hδ M W A L T hl0 hu0 admissible lift hpos
  refine ⟨Y, V, hn, ternary, proj, errors, ?_⟩
  intro K d hadm
  exact sampleCostChange K (incidenceBasis snap (latticeBoundaryAlphabet P)) V d _
    (upper K d hadm)

end
end Q484.Spectral
