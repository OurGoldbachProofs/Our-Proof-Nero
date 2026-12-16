import Q484.Spectral.LatticeCopy
import Q484.Spectral.SweepChamber

namespace Q484.Spectral
noncomputable section
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive

variable {r R : ℕ} {J : Type} [Fintype J] (P : J → FixedPorts r R)
  {g h : Fin r → ℝ} (c : PortChoice P g) (d : PortChoice P h)
  (F : PortSymbols P) {L K : Type} [Fintype L] [Fintype K]
  (s : latticeInputs (chamberPorts P c) → latticeWords (chamberPorts P c) →
    latticeLegs (chamberPorts P c) → L → Bool)
  (t : latticeInputs (chamberPorts P d) → latticeWords (chamberPorts P d) →
    latticeLegs (chamberPorts P d) → K → Bool)

theorem latticeActualSupport :
    latticeRawContraction (chamberPorts P c) s (chamberInput P c F) (chamberOutput P c F) ≠ 0 ↔
    ∃ G, sameBoundary P F G ∧ portsCopy P G ∧ fixedValid P G := by
  rw [latticeRawContraction_eq, latticeContraction_eq]
  exact chamberSupport_iff P c F _

theorem latticeActualSupport_change :
    latticeRawContraction (chamberPorts P c) s (chamberInput P c F) (chamberOutput P c F) ≠ 0 ↔
    latticeRawContraction (chamberPorts P d) t (chamberInput P d F) (chamberOutput P d F) ≠ 0 :=
  (latticeActualSupport P c F s).trans (latticeActualSupport P d F t).symm

private theorem signProductCases (f : L → Bool) :
    (∏ i, if f i then (-1 : ℂ) else 1) = 1 ∨
    (∏ i, if f i then (-1 : ℂ) else 1) = -1 := by
  let z := ∏ i, if f i then (-1 : ℂ) else 1
  have hz : z ^ 2 = 1 := by
    unfold z
    rw [← Finset.prod_pow]
    apply Finset.prod_eq_one
    intro i _
    split <;> norm_num
  have hzero : (z - 1) * (z - (-1)) = 0 := by
    calc
      _ = z ^ 2 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hz
  exact (mul_eq_zero.mp hzero).imp sub_eq_zero.mp sub_eq_zero.mp

theorem latticeRawTernary (x : latticeOutputs (chamberPorts P c))
    (y : latticeInputs (chamberPorts P c)) :
    let z := latticeRawContraction (chamberPorts P c) s y x
    z = 0 ∨ z = 1 ∨ z = -1 := by
  obtain ⟨w,hw,_⟩ := latticeWords_unique (chamberPorts P c) y
  dsimp only
  rw [latticeRawContraction_eq, latticeContraction_eq,
    sweepCoefficient_eq _ _ _ (latticeWords_unique (chamberPorts P c)) y w hw x]
  split
  · exact Or.inr (signProductCases _)
  · exact Or.inl rfl

end
end Q484.Spectral
