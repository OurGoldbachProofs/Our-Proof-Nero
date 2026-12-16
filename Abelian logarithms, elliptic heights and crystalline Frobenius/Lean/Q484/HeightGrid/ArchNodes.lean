import Q484.HeightGrid.Degree

namespace Q484.HeightGrid
open MvPolynomial Q484.Crystal Q484.Criterion Q484.Readout
variable {F V : Type} [Field F] [CharZero F]

noncomputable def nodeMass (σ : F →ₐ[ℚ] ℂ) (L : ℕ) (P : MvPolynomial V F) : ℝ :=
  ∑ d ∈ P.support, ‖σ (P.coeff d)‖ * ∏ i ∈ d.support, (L:ℝ) ^ d i

theorem nodeMass_bound (σ : F →ₐ[ℚ] ℂ) (L : ℕ) (P : MvPolynomial V F) (x : V → Fin L) :
    ‖σ (eval (fun i => gridNode F (x i)) P)‖ ≤ nodeMass σ L P := by
  classical
  rw [MvPolynomial.eval_eq, map_sum]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum ?_)
  intro d _
  rw [map_mul, norm_mul]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)

  rw [map_prod, norm_prod]
  refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  rw [map_pow, norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  simp only [gridNode, map_natCast, Complex.norm_natCast]
  exact_mod_cast (x i).isLt.le

variable {I J X Y : Type} [Finite I] [Fintype J] [DecidableEq J]
  [Fintype (Col I J)] [DecidableEq (Col I J)] [Fintype X] [Fintype Y]
  (row col : J → I) (r : ℕ) (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ)

theorem contract_node_bound (σ : F →ₐ[ℚ] ℂ) (L : ℕ)
    (P : X → Y → Word I J r → MvPolynomial (MarkParam I J) F) (x : MarkParam I J → Fin L)
    (B : ℝ) (hB : 0 ≤ B)
    (hb : ∀ i j, ∑ w, nodeMass σ L (P i j w) *
        nodeMass σ L (coefficients row col r f a F w) ≤ B) :
    ‖fun i j => σ (eval (fun k => gridNode F (x k)) (contract row col r f a (P i j)))‖ ≤ B := by
  refine (pi_norm_le_iff_of_nonneg hB).mpr fun i =>
    (pi_norm_le_iff_of_nonneg hB).mpr fun j => ?_
  simp only [contract, map_sum, map_mul]
  refine (norm_sum_le _ _).trans ((Finset.sum_le_sum ?_).trans (hb i j))
  intro w _
  rw [norm_mul]
  exact mul_le_mul (nodeMass_bound σ L (P i j w) x)
    (nodeMass_bound σ L (coefficients row col r f a F w) x) (norm_nonneg _)
    ((norm_nonneg _).trans (nodeMass_bound σ L (P i j w) x))

end Q484.HeightGrid

