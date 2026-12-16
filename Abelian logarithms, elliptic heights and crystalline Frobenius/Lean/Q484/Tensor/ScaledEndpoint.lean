import Q484.Tensor.WordClear
import Q484.Tensor.WordMap

namespace Q484.Tensor
open MvPolynomial

variable {I J W U K V : Type*} [Fintype I] [DecidableEq I]

theorem scale_weighted_endpoint [CommSemiring K]
    (d : K) (s : Finset W) (w : W → K) (c : Matrix I J K) (letters : W → List U)
    (op : U → Matrix I I K) (E : W → Matrix I J K) :
    weightedWords s w (d • c) letters op (fun k => d • E k) =
      d • weightedWords s w c letters op E := by
  ext i j
  simp only [weightedWords, Matrix.of_apply, Matrix.mul_smul, Matrix.smul_apply,
    smul_eq_mul, mul_add, Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl fun k _ => mul_left_comm _ _ _

variable [Field K]

theorem scale_sampled_endpoint
    (d : K) (s : Finset W) (w : W → K) (c : Matrix I J K) (letters : W → List U)
    (op : U → Matrix I I (MvPolynomial V K)) (E : W → Matrix I J K)
    (L : List (Matrix I I (MvPolynomial V K))) (x : V → K)
    {t : ℕ} (i : Fin t → I) (j : Fin t → J) :
    pathTensor ((L.prod * weightedWords s (fun k => C (w k)) ((d • c).map C)
      letters op (fun k => (d • E k).map C)).map (eval x)) i j =
    d^t * pathTensor ((L.prod * weightedWords s (fun k => C (w k)) (c.map C)
      letters op (fun k => (E k).map C)).map (eval x)) i j := by
  have h (M : Matrix I J K) :
      (d • M).map C = (C d : MvPolynomial V K) • (M.map C : Matrix I J (MvPolynomial V K)) := by
    ext u v
    simp [Matrix.smul_apply]
  simp only [h, scale_weighted_endpoint]
  exact wordClearSample d L _ x i j

theorem scaled_endpoint_norm {F : Type*} [NormedField F]
    (σ : K →+* F) (d : K) (hd : ‖σ d‖ ≤ 1) (M : Matrix I J K)
    (B : ℝ) (h : ∀ i j, ‖σ (M i j)‖ ≤ B) (i : I) (j : J) :
    ‖σ ((d • M) i j)‖ ≤ B := by
  rw [Matrix.smul_apply, smul_eq_mul, map_mul, norm_mul]
  exact (mul_le_of_le_one_left (norm_nonneg _) hd).trans (h i j)

end Q484.Tensor
