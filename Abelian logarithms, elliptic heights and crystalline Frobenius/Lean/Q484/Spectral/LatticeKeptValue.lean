import Q484.Spectral.LatticeSigns
import Q484.Spectral.LatticeCheckDraw
import Q484.Spectral.LatticeSampleSplit
import Q484.Spectral.LatticeSweepValue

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

def latticeKeptValue (l u : ℝ) (w : latticeDraw c seq)
    (x : latticeOutputs (chamberPorts P c)) (y : latticeInputs (chamberPorts P c)) : ℝ :=
  ∑ t ∈ (sweepWords (C := Fin r → Fin R) (I := Fin (R^3)) l u).image sweepMultiplicity,
    sweepPatternEntry e univ (latticeSignedCoeff
      (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
      (latticeSignBits c seq w) x y)
      (latticeSample (K := ℝ) c e E) (latticeSample (K := ℝ) c e Z) (latticeSample (K := ℝ) c e G) t

end
end Q484.Spectral

