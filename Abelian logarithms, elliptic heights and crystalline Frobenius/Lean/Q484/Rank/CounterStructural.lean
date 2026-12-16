import Q484.Rank.StructuralRank
import Q484.Rank.CounterAll

namespace Q484.Rank

theorem counter_structural {L : Type} [Field L] [CharZero L] (u v : L)
    (hi : LinearIndependent ℚ ![u,v]) : structuralRank ℚ (counterMatrix u v) = 2 := by
  let M : Fin 2 → Fin 2 × Fin 2 → ℚ :=
    ![fun z => counterMatrix (1 : ℚ) 0 z.1 z.2, fun z => counterMatrix (0 : ℚ) 1 z.1 z.2]
  have h (i j : Fin 2) : counterMatrix u v i j =
      ∑ s, algebraMap ℚ L (M s (i,j)) * (![u,v] : Fin 2 → L) s := by
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_two, M, counterMatrix]
  rw [structuralRank_eq_fractionRing ℚ _ _ M hi h]
  refine Eq.trans (congrArg Matrix.rank ?_) counter_fraction_rank
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [structuralPolynomial, Fin.sum_univ_two, M, counterMatrix, counterVar, CounterPoly]

end Q484.Rank
