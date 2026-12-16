import Q484.Rank.Affine

namespace Q484.Rank
open MvPolynomial

variable {K L I J : Type*} [Field K] [Field L] [Algebra K L]
    [Fintype I] [Fintype J] [DecidableEq I]

theorem affine_generic (A : Matrix I J K) (B : Matrix J I K) (h : A * B = 1)
    (b : I → K) (x : J → L) (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K (fun i => algebraMap K L (b i) +
      ∑ j, algebraMap K L (A i j) * x j) := by
  let F : I → MvPolynomial J K := fun i => C (b i) + ∑ j, C (A i j) * X j
  let G : J → MvPolynomial I K := fun j => ∑ k, C (B j k) * (X k - C (b k))
  have hG : (fun i => aeval G (F i)) = (X : I → MvPolynomial I K) := by
    funext i
    simp only [F, G, map_add, map_sum, map_mul, aeval_C, aeval_X, MvPolynomial.algebraMap_eq,
      Finset.mul_sum, ← mul_assoc]
    rw [Finset.sum_comm]
    simp_rw [← map_mul, ← Finset.sum_mul, ← map_sum, ← Matrix.mul_apply, h]
    simp [Matrix.one_apply, ite_mul]
  have hF : (fun i => algebraMap K L (b i) + ∑ j, algebraMap K L (A i j) * x j) =
      (fun i => aeval x (F i)) := by
    funext i
    simp [F, map_sum]
  rw [hF]
  intro p q hpq
  have hp : aeval F (p - q) = 0 :=
    (generic_image_zero_iff F hx (p - q)).mp (by rw [map_sub, hpq, sub_self])
  have hg := congrArg (aeval G) hp
  rw [MvPolynomial.comp_aeval_apply F (aeval G), hG, map_zero] at hg
  apply sub_eq_zero.mp
  simpa using hg

theorem linear_generic (A : Matrix I J K) (B : Matrix J I K) (h : A * B = 1)
    (x : J → L) (hx : AlgebraicIndependent K x) :
    AlgebraicIndependent K (fun i => ∑ j, algebraMap K L (A i j) * x j) := by
  simpa using affine_generic A B h 0 x hx

end Q484.Rank

