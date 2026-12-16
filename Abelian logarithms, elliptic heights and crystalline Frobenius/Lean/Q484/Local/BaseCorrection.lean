import Q484.Local.BoundedReplacement

namespace Q484.Local

open MvPolynomial

variable {K I T : Type*} [Field K] [Fintype I]
  {F : Type*} [Field F] [Algebra K F]

/-- Scalar extension of the entire corrected polynomial, including the
constant lift, is the polynomial returned by bounded_polynomial_replacement. -/
theorem base_correction_map (sample : Matrix I I (MvPolynomial T K))
    (correction lift : Matrix I I K) :
    (sample * correction.map C + lift.map C).map (MvPolynomial.map (algebraMap K F)) =
      sample.map (MvPolynomial.map (algebraMap K F)) *
        (correction.map (algebraMap K F)).map C + (lift.map (algebraMap K F)).map C := by
  ext i j : 2
  simp only [Matrix.map_apply, Matrix.add_apply, Matrix.mul_apply, map_add,
    map_sum, map_mul, MvPolynomial.map_C]

/-- Evaluation over the base field commutes with scalar extension at
algebraic interpolation nodes. -/
theorem base_correction_eval (sample : Matrix I I (MvPolynomial T K))
    (correction lift : Matrix I I K) (x : T → K) (i j : I) :
    algebraMap K F (eval x ((sample * correction.map C + lift.map C : Matrix I I (MvPolynomial T K)) i j)) =
      eval (fun t => algebraMap K F (x t))
        ((sample.map (MvPolynomial.map (algebraMap K F)) *
          (correction.map (algebraMap K F)).map C + (lift.map (algebraMap K F)).map C : Matrix I I (MvPolynomial T F)) i j) := by
  rw [← base_correction_map, Matrix.map_apply]
  generalize (sample * correction.map C + lift.map C : Matrix I I (MvPolynomial T K)) i j = p
  induction p using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add, hp, hq]
  | mul_X p t hp => simp only [map_mul, MvPolynomial.map_X, eval_X, hp]

/-- At the true point the variables need only take values in the completion.
Transfer the two bounds without asking for a base-field preimage of x. -/
theorem base_correction_residual {E : Type*} [NormedField E] [Algebra K E]
    (sample : Matrix I I (MvPolynomial T K)) (correction lift : Matrix I I K)
    (x : T → E) (L : Matrix I I E) (P size : ℝ) :
    let shifted := sample.map (MvPolynomial.map (algebraMap K E)) *
        (correction.map (algebraMap K E)).map C + (lift.map (algebraMap K E)).map C
    ((∀ i j, ‖L i j - eval x (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval x (shifted i j)‖ ≤ size) →
    let base := sample * correction.map C + lift.map C
    (∀ i j, ‖L i j - eval₂ (algebraMap K E) x (base i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
        ∀ i j, ‖eval₂ (algebraMap K E) x (base i j)‖ ≤ size := by
  intro shifted h base
  have he (i j : I) : eval₂ (algebraMap K E) x (base i j) = eval x (shifted i j) := by
    unfold shifted
    rw [← base_correction_map, Matrix.map_apply]
    change eval₂ (algebraMap K E) x (base i j) =
      eval x (MvPolynomial.map (algebraMap K E) (base i j))
    generalize base i j = p
    induction p using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp only [eval₂_add, map_add, hp, hq]
    | mul_X p t hp => simp only [eval₂_mul, eval₂_X, map_mul, MvPolynomial.map_X, eval_X, hp]
  simpa only [he] using h

end Q484.Local

