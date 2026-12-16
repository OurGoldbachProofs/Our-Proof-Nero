import Q484.Spectral.LatticeCellFamily
import Q484.Spectral.SweepGridSum

namespace Q484.Spectral
noncomputable section
open Real
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (E Z G : CellArray c ℝ) {l u M A L C δ : ℝ}

theorem latticeCellAllowance (p : GridProfile r R l u)
    (Q : (Fin r → Fin R) → OrdinarySystem (Fin r)) (t : (Fin r → Fin R) → ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (scale : ∀ o, t o ∈ Set.Icc (0:ℝ) L)
    (hE : E ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) E ≤ A)
    (hZ : Z ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) Z ≤ M)
    (hG : G ≠ 0 → ∀ o, latticeCellCost c (Q o) (t o) G ≤ A)
    (y : ℝ)
    (transport : y ≤
      (∑ o, sweepCellValue p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t o / R) +
        (R : ℝ)^(r+2) * (C*δ)) :
    y ≤ gridAllowance r R M A L l u C δ p :=
  gridAllowanceOfCells p Q (latticeSiteAlphabet P) (latticeCellFamily c E Z G) t
    hR hM ha hL scale (latticeCellSingle c E Z G Q t M A hE hZ hG) y transport

end
end Q484.Spectral
