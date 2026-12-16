import Q484.Local.Replacement

namespace Q484.Local

open MvPolynomial

/-- At a receiving place extend the polynomial coefficients first.
The constant lift has exactly the error supplied by joint_lift.
The resulting estimate is for one shift, before forming chains or powers. -/
theorem local_shift_residual {K F I V : Type*} [Field K] [NormedField F]
    [Algebra K F] [Fintype I] [DecidableEq I]
    (ultra : ∀ x y : F, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (L original correction : Matrix I I F)
    (sample : Matrix I I (MvPolynomial V F)) (x : V → F)
    (lift : Matrix I I K) (P B : ℝ) (hB : (2 : ℝ) ^ (-40 * P) ≤ B)
    (hL : ∀ i j, ‖L i j‖ ≤ B)
    (ht : ∀ i j, ‖(original - sample.map (eval x)) i j‖ ≤ (2 : ℝ) ^ (-40 * P))
    (hl : ∀ i j, ‖(L - original + sample.map (eval x) * (1 - correction) -
      lift.map (algebraMap K F)) i j‖ ≤ (2 : ℝ) ^ (-40 * P)) :
    let shifted : Matrix I I (MvPolynomial V F) :=
      sample * correction.map C + (lift.map (algebraMap K F)).map C
    (∀ i j, ‖L i j - eval x (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P)) ∧
      ∀ i j, ‖eval x (shifted i j)‖ ≤ B := by
  intro shifted
  have he (i j : I) : eval x (shifted i j) =
      (sample.map (eval x) * correction + lift.map (algebraMap K F)) i j := by
    simp only [shifted, Matrix.add_apply, Matrix.mul_apply, Matrix.map_apply,
      map_add, map_sum, map_mul, eval_C]
  have herr (i j : I) : ‖L i j - eval x (shifted i j)‖ ≤ (2 : ℝ) ^ (-40 * P) := by
    rw [he, ← Matrix.sub_apply, replacement_error_identity L original,
      Matrix.add_apply]
    exact (ultra _ _).trans (max_le (ht i j) (hl i j))
  refine ⟨herr, fun i j => ?_⟩
  have h := (ultra (eval x (shifted i j) - L i j) (L i j)).trans
    (max_le ((norm_sub_rev _ _).le.trans ((herr i j).trans hB)) (hL i j))
  rwa [sub_add_cancel] at h

end Q484.Local
