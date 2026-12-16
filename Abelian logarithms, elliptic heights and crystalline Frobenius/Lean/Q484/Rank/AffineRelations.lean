import Q484.Rank.AffineIdeal
import Q484.Rank.AffineTrdeg

namespace Q484.Rank
open MvPolynomial Matrix

variable {K L I J : Type*} [Field K] [Field L] [Algebra K L] [Fintype I] [Fintype J]

/-- All polynomial relations and the transcendence degree of an affine
image of an algebraically independent tuple. -/
theorem affine_relations (A : Matrix I J K) (b : I → K) (y : I → L) (x : J → L)
    (hx : AlgebraicIndependent K x)
    (hy : y = fun i => algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * x j) :
    RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] L) =
      Ideal.span (affineEquation b '' {v | v ᵥ* A = 0}) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = A.rank := by
  subst y
  obtain ⟨B, h⟩ := matrixSplit A
  exact ⟨affineIdeal_generic A B h b hx, affine_trdeg A b x hx⟩

theorem linear_relations (A : Matrix I J K) (y : I → L) (x : J → L)
    (hx : AlgebraicIndependent K x)
    (hy : y = fun i => ∑ j, algebraMap K L (A i j) * x j) :
    RingHom.ker (aeval y : MvPolynomial I K →ₐ[K] L) =
      Ideal.span (affineEquation 0 '' {v | v ᵥ* A = 0}) ∧
    Algebra.trdeg K (IntermediateField.adjoin K (Set.range y)) = A.rank := by
  apply affine_relations A 0 y x hx
  simpa only [Pi.zero_apply, map_zero, zero_add] using hy

end Q484.Rank
