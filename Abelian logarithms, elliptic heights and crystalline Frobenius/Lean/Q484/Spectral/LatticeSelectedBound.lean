import Q484.Spectral.LatticeUniformMesh
import Q484.Spectral.LatticeSnappedCost
import Q484.Spectral.GridUniformCost
namespace Q484.Spectral
open Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split in
set_option maxHeartbeats 1600000 in
theorem latticeSelectedBound (b q : ℕ) (ε l u : ℝ) 
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ) (hR : 0 < R) {δ : ℝ} (hδ : 0 < δ)
    (M A L T : ℝ) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L) (hl0 : 0 ≤ l) (hu0 : 0 ≤ u) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    ∃ seq : Fin (Fintype.card (SweepNode P)) ≃ SweepNode P,
      (∀ v v', SweepEdge c v v' → seq.symm v < seq.symm v') ∧
      ∃ w : latticeDraw c seq,
        let snap := latticeMeshMap P x origin hR hδ
        let Y := latticeMeshExact c seq w (latticeSignBits c seq w) snap
        let V := latticeKeptMatrix c seq (latticeBoxEquiv R r) E Z G l u w
        (∀ z, Y z = 0 ∨ Y z = 1 ∨ Y z = -1) ∧
        (∀ {h : Fin r → ℝ} (d : PortChoice P h),
          Function.Bijective (fun z : {z // Y z ≠ 0} => (latticeMeshEquiv d snap z.val).2)) ∧
        (∀ z, ∃ p a : ℤ,
          Y z = gridReindex (latticeMeshEquiv c snap) V z +
            ((2 ^ ⌈rate * N⌉₊ * (p : ℝ) : ℝ) : ℂ) +
            (((a : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
          |(a : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate * N))) ∧
        (0 < rate * N →
          ∀ (H : OrdinarySystem ↥(latticeLocations P))
            (K : OrdinarySystem ↥(sweepMesh (‖origin‖ + ∑ j, ‖x j‖) δ))
            (Q : (Fin r → Fin R) → OrdinarySystem (Fin r))
            (t : (Fin r → Fin R) → ℝ) (a d : ℝ), 0 ≤ a → d ∈ Set.Icc (0:ℝ) T →
            (∀ o, t o ∈ Set.Icc (0:ℝ) L) →
            (E ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) E ≤ A) →
            (Z ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) Z ≤ M) →
            (G ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) G ≤ A) →
            (∀ o (B : (∀ s, latticeBlockAlphabet P s) → ℂ), B ≠ 0 →
              a * (log (H.placed (latticeLocation P o) (latticeBlockAlphabet P) B) / log 2) ≤
                t o * (log ((Q o).value (latticeBlockAlphabet P) B) / log 2) / R) →
            (∀ U : (∀ y, latticeBoundaryAlphabet P y) → ℂ, U ≠ 0 →
              d * (log (K.placed snap (latticeBoundaryAlphabet P) U) / log 2) ≤
                a * (log (H.value (latticeBoundaryAlphabet P) U) / log 2) +
                  latticeMeshLoss P x origin hR hδ) →
            gridMatrixCost (latticeMeshEquiv c snap) K d V ≤ gridUniformCost r R M A L l u
              (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T) := by
  intro N rate
  obtain ⟨seq,ord,w,hw⟩ := latticeUniformMesh c E Z G split b q ε l u he hq hu hl hZ hG
  refine ⟨seq,ord,w,?_⟩
  intro snap Y V
  obtain ⟨ternary,proj,errors,upper⟩ := hw snap
  refine ⟨ternary,proj,errors,?_⟩
  intro hpos H K Q t a d hscale hd scale hE' hZ' hG' rescale move
  obtain ⟨bound⟩ := upper hpos K d M A L
    (2 * ∑ j, ((P j).sites.card : ℝ) * r * (P j).m) δ T hd
    (fun p hp => latticeSnappedCost c seq (latticeBoxEquiv R r) E Z G l u w p H Q t
      hR hM ha hL hscale scale hE' hZ' hG' rescale x origin hδ K d move hp)
  exact bound.uniform hl0 hu0

end
end Q484.Spectral
