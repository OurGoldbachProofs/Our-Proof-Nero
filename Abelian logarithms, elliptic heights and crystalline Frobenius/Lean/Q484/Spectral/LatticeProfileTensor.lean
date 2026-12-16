import Q484.Spectral.LatticeKeptValue
import Q484.Spectral.SweepGrid

namespace Q484.Spectral
open Finset
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ) (l u : ℝ) (w : latticeDraw c seq)

def latticeProfileTensor (p : GridProfile r R l u)
    (x : latticeOutputs (chamberPorts P c)) (y : latticeInputs (chamberPorts P c)) : ℂ :=
  (sweepPatternEntry e univ (latticeSignedCoeff
    (shuffledPorts (chamberPorts P c) (latticeDrawShuffle c seq w))
    (latticeSignBits c seq w) x y)
    (latticeSample (K := ℝ) c e E) (latticeSample (K := ℝ) c e Z) (latticeSample (K := ℝ) c e G) p.val : ℝ)

theorem latticeProfileTensor_sum (x : latticeOutputs (chamberPorts P c))
    (y : latticeInputs (chamberPorts P c)) :
    (∑ p : GridProfile r R l u, latticeProfileTensor c seq e E Z G l u w p x y) =
      (latticeKeptValue c seq e E Z G l u w x y : ℂ) := by
  unfold latticeKeptValue
  rw [Complex.ofReal_sum, ← Finset.sum_attach
    ((sweepWords (C := Fin r → Fin R) (I := Fin (R^3)) l u).image sweepMultiplicity)] <;> rfl

end
end Q484.Spectral

