import Q484.Spectral.LatticeTwoErrors
import Q484.Spectral.LatticeApproximant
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
theorem latticeActual (b q : ℕ) (ε l u : ℝ)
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
        (0 < rate * N → ∀ y, ∃ x, V x y ≠ 0) ∧
        ∀ x y, ∃ p z : ℤ,
          latticeRawContraction (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
            (latticeSignBits c seq w) y x =
            ((V x y + 2 ^ ⌈rate * N⌉₊ * (p : ℝ) + (z : ℝ) / 2 ^ (b * (R*N)) : ℝ) : ℂ) ∧
          |(z : ℝ) / 2 ^ (b * (R*N))| ≤ (2 : ℝ)^(-(rate * N)) := by
  intro N rate
  obtain ⟨seq,ord⟩ := sweepOrder c
  obtain ⟨ha,hc⟩ := latticeInputSize_default c
  obtain ⟨w,hw⟩ := latticeTwoErrors c seq ord (latticeBoxEquiv R r) E Z G split
    b q ε l u _ _ he hq hu hl ha hc hZ hG
  refine ⟨seq,ord,w,?_⟩
  intro V
  refine ⟨fun hpos => ?_,?_⟩
  · apply latticeApproximant_column
      (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
      (latticeSignBits c seq w) V (rate * N) hpos (b * (R*N))
    intro x y
    obtain ⟨p,z,hp,hz⟩ := hw x y
    exact ⟨p,z,hp,by rw [← neg_mul]; exact hz⟩
  · intro x y
    obtain ⟨p,z,hp,hz⟩ := hw x y
    exact ⟨p,z,hp,by rw [← neg_mul]; exact hz⟩

end
end Q484.Spectral
