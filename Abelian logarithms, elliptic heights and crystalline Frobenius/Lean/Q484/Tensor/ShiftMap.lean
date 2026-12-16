import Q484.Tensor.WordMap
import Q484.Tensor.ShiftStation

namespace Q484.Tensor
open MvPolynomial
variable {I V F K : Type*} [Fintype I] [Field F] [NormedField K]

theorem shift_map (σ : F →+* K) (sample : Matrix I I (MvPolynomial V F))
    (correction lift : Matrix I I F) :
    (sample * correction.map C + lift.map C).map (MvPolynomial.map σ) =
      sample.map (MvPolynomial.map σ) * (correction.map σ).map C + (lift.map σ).map C := by
  ext i j
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add, map_sum,
    map_mul, MvPolynomial.map_C]

theorem shift_map_pair (σ : F →+* K) (sample : Matrix I I (MvPolynomial V F))
    (A correction lift : Matrix I I F) (x : V → K) (B δ : ℝ)
    (h : ∀ i j, localPair B δ (σ (A i j)) (eval x ((
      sample.map (MvPolynomial.map σ) * (correction.map σ).map C +
        (lift.map σ).map C : Matrix I I (MvPolynomial V K)) i j))) (i j : I) :
    localPair B δ (σ (A i j))
      (eval x (MvPolynomial.map σ ((sample * correction.map C + lift.map C :
        Matrix I I (MvPolynomial V F)) i j))) := by
  have H := h i j
  rw [← shift_map] at H
  exact H

end Q484.Tensor
