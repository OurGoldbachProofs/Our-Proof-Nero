import Q484.Curve.Generic

namespace Q484.Rank
open MvPolynomial

theorem matrix_baseChange {R S : Type} [Fintype R] [Fintype S]
    (K : Type) [Field K] [CharZero K] (B : Matrix R S ℚ) :
    (B.map (algebraMap ℚ K)).rank = B.rank := by
  let x : Empty → K := Empty.elim
  let y : Empty → ℚ := Empty.elim
  have hx : AlgebraicIndependent ℚ x := algebraicIndependent_empty_type
  have hy : AlgebraicIndependent ℚ y := algebraicIndependent_empty_type
  let M : Matrix R S (MvPolynomial Empty ℚ) := B.map C
  have hK : M.map (aeval x) = B.map (algebraMap ℚ K) := by
    ext i j
    simp [M]
  have hQ : M.map (aeval y) = B := by
    ext i j
    simp [M]
  have h := Curve.generic_rank_eq M hx hy
  rwa [hK, hQ] at h

end Q484.Rank
