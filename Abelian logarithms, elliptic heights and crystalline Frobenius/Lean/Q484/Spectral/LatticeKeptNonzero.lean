import Q484.Spectral.LatticeTwoErrors
import Q484.Spectral.LatticeApproximant

namespace Q484.Spectral
open Real Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (ord : ∀ u v, SweepEdge c u v → seq.symm u < seq.symm v)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ)
  (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))

include split ord in
set_option maxHeartbeats 1400000 in
theorem latticeKeptNonzero (b q : ℕ) (ε l u C A : ℝ)
    (he : Real.sqrt (frobeniusSq (fun x y => (E x y : ℂ))) /
      Real.sqrt (frobeniusSq (latticeCellMatrix c)) = ε)
    (hq : 0 < q) (hu : (b : ℝ) / (b + (q : ℝ)) < u) (hl : log (1+3*ε) / log 2 < l)
    (ha : (Fintype.card (latticeInputs (chamberPorts P c)) : ℝ) ≤ 2 ^ A) (hc : A ≤ C * N)
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    (hpos : 0 < sweepCommonRate (u*q-(1-u)*b) ((2 : ℝ)^(-l)*(1+3*ε)) C R * N) :
    ∃ w : latticeDraw c seq, latticeKeptValue c seq e E Z G l u w ≠ 0 := by
  obtain ⟨w, hw⟩ := latticeTwoErrors c seq ord e E Z G split b q ε l u C A
    he hq hu hl ha hc hZ hG
  refine ⟨w, latticeApproximant
    (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
    (latticeSignBits c seq w) (latticeKeptValue c seq e E Z G l u w)
    _ hpos (b * (R*N)) ?_⟩
  intro x y
  obtain ⟨p, z, hp, hz⟩ := hw x y
  exact ⟨p, z, hp, by rw [← neg_mul]; exact hz⟩

end
end Q484.Spectral
