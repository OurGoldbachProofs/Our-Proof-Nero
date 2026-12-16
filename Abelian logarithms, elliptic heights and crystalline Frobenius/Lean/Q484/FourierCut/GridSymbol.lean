import Q484.FourierCut.ComplexJets
import Q484.FourierCut.FlattenOne
import Q484.FourierCut.GridLift

namespace Q484.FourierCut
open Q484.Readout Q484.Main

variable {d n N : ℕ}

theorem axisFrequency_explicit (u : Fin d → ℤ) (i : Fin d) :
    axisFrequency u i = 2 * (Real.pi : ℂ) * Complex.I * (u i : ℂ) := by
  unfold axisFrequency phaseZ
  rw [Finset.sum_eq_single i]
  · simp only [Pi.single_eq_same, mul_one]
    push_cast
    ring
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

theorem complexSymbol_axisFrequency (v : Fin d → Fin d → ℂ) (u : Fin d → ℤ) (i : Fin d) :
    complexSymbol v axisFrequency u i =
      2 * (Real.pi : ℂ) * Complex.I * ∑ j, v i j * (u j : ℂ) := by
  rw [complexSymbol, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [axisFrequency_explicit]
  ring

theorem realPhase_gridPoint (x : Fin d → Fin N) (u : Fin d → ℤ) :
    realPhase (gridPoint x) u =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (∑ j, (u j : ℂ) * ((x j).val : ℂ)) / N) := by
  rw [realPhase_eq_exp, phaseZ]
  apply congrArg Complex.exp
  unfold gridPoint
  push_cast
  simp only [← mul_div_assoc, ← Finset.sum_div]
  ring

theorem realPhase_flattenOne [NeZero N] (g : FullGrid (Fin n) N)
    (u : Fin (Fintype.card (Fin 1 × Letter (Fin n))) → ℤ) :
    realPhase (gridPoint (flattenOne n N g)) u =
      Complex.exp (2 * (Real.pi : ℂ) * Complex.I *
        (∑ l : Letter (Fin n), (u (Fintype.equivFin (Fin 1 × Letter (Fin n)) (0,l)) : ℂ) *
          ((fullGridEquiv (Fin n) N g l).val : ℂ)) / N) := by
  rw [realPhase_gridPoint, ← Equiv.sum_comp (Fintype.equivFin (Fin 1 × Letter (Fin n)))
    (fun j => (u j : ℂ) * (((flattenOne n N g) j).val : ℂ))]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_one, flattenOne_apply, fullGridFlatten_index]

end Q484.FourierCut
