import Q484.Spectral.LatticeActualGrid
import Q484.Spectral.LatticeMeshProjection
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
theorem latticeUniformMesh (b q : ℕ) (ε l u : ℝ) 
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ)) :
    let N := R^(r+2)
    let rate := sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε))
      (∑ a, ((P a).sites.card : ℝ) * r * (P a).m) R
    ∃ seq : Fin (Fintype.card (SweepNode P)) ≃ SweepNode P,
      (∀ v v', SweepEdge c v v' → seq.symm v < seq.symm v') ∧
      ∃ w : latticeDraw c seq,
        ∀ {S : Type} [Fintype S] [DecidableEq S] (snap : ↥(latticeLocations P) → S),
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
        (0 < rate * N → ∀ (H : OrdinarySystem S) (a M A L C δ T : ℝ),
          a ∈ Set.Icc (0:ℝ) T →
          (∀ p, latticeProfileTensor c seq (latticeBoxEquiv R r) E Z G l u w p ≠ 0 →
            gridMatrixCost (latticeMeshEquiv c snap) H a
              (latticeProfileTensor c seq (latticeBoxEquiv R r) E Z G l u w p) ≤
              gridAllowance r R M A L l u C δ p) →
          Nonempty (GridTensorSum r R M A L l u C δ T
            (gridMatrixCost (latticeMeshEquiv c snap) H a V))) := by
  intro N rate
  obtain ⟨seq,ord,w,hgrid,hw⟩ := latticeActualGrid c E Z G split b q ε l u he hq hu hl hZ hG
  refine ⟨seq,ord,w,?_⟩
  intro S instS instEq snap Y V
  refine ⟨fun z => latticeDrawTernary c seq w (latticeSignBits c seq w)
      (latticeBoundaryEquivLocations P ((incidenceEquiv snap (latticeBoundaryAlphabet P)).symm z)),
    fun {_} d => latticeMeshProjection c d seq w (latticeSignBits c seq w) snap,
    ?_,fun hpos => hgrid hpos (latticeMeshEquiv c snap)⟩
  intro z
  obtain ⟨p,a,hp,ha⟩ := hw (latticeMeshEquiv c snap z).1 (latticeMeshEquiv c snap z).2
  refine ⟨p,a,?_,ha⟩
  rw [Complex.ofReal_add,Complex.ofReal_add] at hp
  exact hp

end
end Q484.Spectral

