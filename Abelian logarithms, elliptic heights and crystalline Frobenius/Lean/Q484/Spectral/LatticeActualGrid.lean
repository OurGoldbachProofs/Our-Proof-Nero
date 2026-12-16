import Q484.Spectral.LatticeActual
import Q484.Spectral.LatticeProfileCost
import Q484.Spectral.LatticeInputSize
import Q484.Spectral.SweepOrder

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
theorem latticeActualGrid (b q : ℕ) (ε l u : ℝ) 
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
        let V := latticeKeptValue c seq (latticeBoxEquiv R r) E Z G l u w
        (0 < rate * N → ∀ {S : Type} [Fintype S] {D : S → Type} [∀ s, Fintype (D s)]
          (f : (∀ s, D s) ≃ latticeOutputs (chamberPorts P c) × latticeInputs (chamberPorts P c))
          (H : OrdinarySystem S) (a M A L C δ T : ℝ), a ∈ Set.Icc (0:ℝ) T →
          (∀ p, latticeProfileTensor c seq (latticeBoxEquiv R r) E Z G l u w p ≠ 0 →
            gridMatrixCost f H a (latticeProfileTensor c seq (latticeBoxEquiv R r) E Z G l u w p) ≤
              gridAllowance r R M A L l u C δ p) →
          Nonempty (GridTensorSum r R M A L l u C δ T
            (gridMatrixCost f H a (latticeKeptMatrix c seq (latticeBoxEquiv R r) E Z G l u w)))) ∧
        ∀ x y, ∃ p z : ℤ,
          latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
            (latticeSignBits c seq w) y x =
            ((V x y + 2 ^ ⌈rate * N⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
          |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate * N)) := by
  intro N rate
  obtain ⟨seq,ord,w,hn,hw⟩ := latticeActual c E Z G split b q ε l u he hq hu hl hZ hG
  refine ⟨seq,ord,w,?_,hw⟩
  intro hpos S instS D instD f H a M A L C δ T scale bound
  refine ⟨latticeProfileCost c seq (latticeBoxEquiv R r) E Z G l u w f H a scale ?_ bound⟩
  obtain ⟨x,hx⟩ := hn hpos (fun _ _ _ _ => 0)
  intro hzero
  have h := congrFun (congrFun hzero x) (fun _ _ _ _ => 0)
  apply hx
  exact Complex.ofReal_eq_zero.mp h

end
end Q484.Spectral

