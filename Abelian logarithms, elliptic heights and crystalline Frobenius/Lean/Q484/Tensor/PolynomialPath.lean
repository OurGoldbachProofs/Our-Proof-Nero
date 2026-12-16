import Q484.Tensor.PoweredCartesian
import Q484.Tensor.Degree

namespace Q484.Tensor
open MvPolynomial

variable {I J V K : Type*} [Fintype I] [DecidableEq I]

section
variable [Field K]

/-- The terminal rectangular matrix contributes one further factor. -/
theorem polynomialPathDegree (L : List (Matrix I I (MvPolynomial V K)))
    (D : Matrix I J (MvPolynomial V K)) (d : ℕ)
    (hL : ∀ A ∈ L, ∀ i j, (A i j).totalDegree ≤ d)
    (hD : ∀ i j, (D i j).totalDegree ≤ d) (i : I) (j : J) :
    ((L.prod * D) i j).totalDegree ≤ (L.length + 1) * d := by
  induction L generalizing i with
  | nil => simpa using hD i j
  | cons A L ih =>
    rw [List.prod_cons, Matrix.mul_assoc, Matrix.mul_apply, List.length_cons,
      Nat.succ_mul, Nat.add_comm (_ * d)]
    refine (totalDegree_finsetSum Finset.univ
      (fun k => A i k * (L.prod * D) k j)).trans ?_
    refine Finset.sup_le fun k _ => ?_
    refine le_trans ?_ (Nat.add_le_add (hL A (by simp) i k)
      (ih (fun B h => hL B (List.mem_cons_of_mem A h)) k))
    apply MvPolynomial.totalDegree_mul

theorem polynomialPathEval (L : List (Matrix I I (MvPolynomial V K)))
    (D : Matrix I J (MvPolynomial V K)) (x : V → K) :
    (L.prod * D).map (eval x) =
      (L.map (fun A => A.map (eval x))).prod * D.map (eval x) := by
  induction L with
  | nil => simp
  | cons A L ih =>
    rw [List.prod_cons, Matrix.mul_assoc, List.map_cons, List.prod_cons,
      Matrix.mul_assoc, ← ih]
    ext i j
    simp only [Matrix.map_apply, Matrix.mul_apply, map_sum, map_mul]
end

/-- Lines 778–809. At each grid point evaluate each station separately. -/
theorem polynomialPathCartesian [NormedField K] [CharZero K] [Fintype V] [DecidableEq V]
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L : List (Matrix I I (MvPolynomial V K))) (D : Matrix I J (MvPolynomial V K))
    (t d : ℕ) (hL : ∀ A ∈ L, ∀ i j, (A i j).totalDegree ≤ d)
    (hD : ∀ i j, (D i j).totalDegree ≤ d)
    (x : V → K) (nodes : V → Fin (t * ((L.length + 1) * d) + 1) → K)
    (hnodes : ∀ v, Function.Injective (nodes v)) (M : Matrix I J K)
    {B δ : ℝ} (hB : 1 ≤ B) (hd : 0 ≤ δ) (hf : ∀ i j, ‖M i j‖ ≤ B)
    (hg : ∀ i j, ‖eval x ((L.prod * D) i j)‖ ≤ B)
    (he : ∀ i j, ‖M i j - eval x ((L.prod * D) i j)‖ ≤ δ)
    (i : Fin t → I) (j : Fin t → J) :
    ‖pathTensor M i j -
      ∑ a : V → Fin (t * ((L.length + 1) * d) + 1),
        pathTensor ((L.map (fun A => A.map (eval (fun v => nodes v (a v))))).prod *
          D.map (eval (fun v => nodes v (a v)))) i j *
        ∏ v, (Lagrange.basis Finset.univ (nodes v) (a v)).eval (x v)‖ ≤ δ * B ^ t := by
  simpa only [polynomialPathEval] using
    powered_cartesian_error ultra t _ (L.prod * D) (polynomialPathDegree L D d hL hD)
      x nodes hnodes M hB hd hf hg he i j

end Q484.Tensor
