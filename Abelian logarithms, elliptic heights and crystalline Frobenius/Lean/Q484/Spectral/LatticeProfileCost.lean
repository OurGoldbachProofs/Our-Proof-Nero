import Q484.Spectral.LatticeProfileTensor
import Q484.Spectral.SweepGridMatrix

namespace Q484.Spectral
open Real
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R n N : ℕ} {J : Type} [Fintype J] {P : J → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g) (seq : Fin n ≃ SweepNode P)
  (e : Fin (R*N) ≃ (Fin r → Fin R) × Fin (R^3))
  (E Z G : CellArray c ℝ) (l u : ℝ) (w : latticeDraw c seq)

def latticeKeptMatrix (x : latticeOutputs (chamberPorts P c))
    (y : latticeInputs (chamberPorts P c)) : ℂ :=
  latticeKeptValue c seq e E Z G l u w x y

theorem latticeKeptMatrix_ne_zero (hn : latticeKeptValue c seq e E Z G l u w ≠ 0) :
    latticeKeptMatrix c seq e E Z G l u w ≠ 0 := by
  intro h
  apply hn
  funext x y
  simpa only [latticeKeptMatrix, Pi.zero_apply, Complex.ofReal_eq_zero] using
    congrFun (congrFun h x) y

theorem latticeKeptMatrix_eq :
    latticeKeptMatrix c seq e E Z G l u w =
      ∑ p, latticeProfileTensor c seq e E Z G l u w p := by
  funext x y
  simp only [Finset.sum_apply]
  exact (latticeProfileTensor_sum c seq e E Z G l u w x y).symm

variable {S : Type} [Fintype S] {D : S → Type} [∀ s, Fintype (D s)]
  (b : (∀ s, D s) ≃ latticeOutputs (chamberPorts P c) × latticeInputs (chamberPorts P c))
  (H : OrdinarySystem S) (a : ℝ) {M A L C δ T : ℝ}

def latticeProfileCost (scale : a ∈ Set.Icc (0:ℝ) T)
    (hn : latticeKeptMatrix c seq e E Z G l u w ≠ 0)
    (bound : ∀ p, latticeProfileTensor c seq e E Z G l u w p ≠ 0 →
      gridMatrixCost b H a (latticeProfileTensor c seq e E Z G l u w p) ≤
        gridAllowance r R M A L l u C δ p) :
    GridTensorSum r R M A L l u C δ T
      (gridMatrixCost b H a (latticeKeptMatrix c seq e E Z G l u w)) := by
  rw [latticeKeptMatrix_eq] at hn ⊢
  exact gridTensorSumOfMatrix b H a (latticeProfileTensor c seq e E Z G l u w) scale hn bound

def latticeProfileCostOfCells (scale : a ∈ Set.Icc (0:ℝ) T)
    (hn : latticeKeptMatrix c seq e E Z G l u w ≠ 0)
    {B : Type} [Fintype B] (Q : (Fin r → Fin R) → OrdinarySystem B)
    (d : B → Type) [∀ i, Fintype (d i)]
    (V : (Fin r → Fin R) → Fin (R^3) → Fin 3 → (∀ i, d i) → ℂ)
    (t : (Fin r → Fin R) → ℝ)
    (hR : 0 < R) (hM : 0 ≤ M) (ha : 0 ≤ A) (hL : 0 ≤ L)
    (ht : ∀ z, t z ∈ Set.Icc (0:ℝ) L)
    (single : ∀ z i j, V z i j ≠ 0 →
      t z * (log ((Q z).value d (V z i j)) / log 2) ≤ if j = 0 then M else A)
    (transport : ∀ p, latticeProfileTensor c seq e E Z G l u w p ≠ 0 →
      gridMatrixCost b H a (latticeProfileTensor c seq e E Z G l u w p) ≤
        (∑ z, sweepCellValue p Q d V t z / R) + (R : ℝ)^(r+2) * (C*δ)) :
    GridTensorSum r R M A L l u C δ T
      (gridMatrixCost b H a (latticeKeptMatrix c seq e E Z G l u w)) :=
  latticeProfileCost c seq e E Z G l u w b H a scale hn fun p hp =>
    gridAllowanceOfCells p Q d V t hR hM ha hL ht single _ (transport p hp)

end
end Q484.Spectral
