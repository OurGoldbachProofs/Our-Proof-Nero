import Q484.Rank.Matrix
import Q484.Rank.GenericMaximum

namespace Q484.Rank

open Matrix MvPolynomial

variable {σ ι κ K L : Type*} [Field K] [CharZero K] [Field L] [CharZero L]
  [Fintype ι] [Fintype κ]

/-- A rational polynomial matrix has the same rank at independent tuples
in any two characteristic-zero fields. -/
theorem rank_aeval_eq (M : Matrix ι κ (MvPolynomial σ ℚ))
    {x : σ → K} {z : σ → L}
    (hx : AlgebraicIndependent ℚ x) (hz : AlgebraicIndependent ℚ z) :
    (M.map (aeval x)).rank = (M.map (aeval z)).rank := by
  obtain ⟨a, ha⟩ := exists_rank_aeval_eq M hx
  obtain ⟨b, hb⟩ := exists_rank_aeval_eq M hz
  exact le_antisymm (ha.ge.trans (rank_aeval_le M hz a))
    (hb.ge.trans (rank_aeval_le M hx b))

/-- The generic rank in §11 agrees with rank over the rational function field. -/
theorem rank_aeval_eq_fractionRing (M : Matrix ι κ (MvPolynomial σ ℚ))
    {x : σ → K} (hx : AlgebraicIndependent ℚ x) :
    (M.map (aeval x)).rank =
      (M.map (algebraMap (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ)))).rank := by
  let f := IsScalarTower.toAlgHom ℚ (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))
  have he : (aeval (fun i : σ => f (X i)) :
      MvPolynomial σ ℚ →ₐ[ℚ] FractionRing (MvPolynomial σ ℚ)) = f := by
    ext i
    simp
  have hz : AlgebraicIndependent ℚ (fun i : σ => f (X i)) := by
    change Function.Injective (aeval (fun i : σ => f (X i)) :
      MvPolynomial σ ℚ →ₐ[ℚ] FractionRing (MvPolynomial σ ℚ))
    rw [he]
    exact IsFractionRing.injective (MvPolynomial σ ℚ) (FractionRing (MvPolynomial σ ℚ))
  have hr := rank_aeval_eq M hx hz
  rw [he] at hr
  exact hr

end Q484.Rank
