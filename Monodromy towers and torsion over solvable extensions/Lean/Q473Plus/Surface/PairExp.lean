import Q473Plus.Surface.IntegralTangent

namespace Q473Plus.Surface
open NormedSpace Matrix
variable {p : ℕ} [Fact p.Prime]

theorem pair_exp (M N : Matrix (Fin 4) (Fin 4) ℤ_[p])
    (adj : ∀ X Y, standardPair (M *ᵥ X) Y = standardPair X (N *ᵥ Y))
    (sm : rationalOperator p M ∈ Metric.eball 0 (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (sn : rationalOperator p N ∈ Metric.eball 0 (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (X Y : Fin 4 → ℤ_[p]) :
    standardPair (exp (rationalOperator p M) (rationalVector p X)) (rationalVector p Y) =
      standardPair (rationalVector p X) (exp (rationalOperator p N) (rationalVector p Y)) := by
  let L : SurfaceEnd p →ₗ[ℚ_[p]] ℚ_[p] :=
    { toFun := fun T => standardPair (T (rationalVector p X)) (rationalVector p Y)
      map_add' := by intro T U; simp [standardPair]; ring
      map_smul' := by intro s T; simp [standardPair]; ring }
  let R : SurfaceEnd p →ₗ[ℚ_[p]] ℚ_[p] :=
    { toFun := fun T => standardPair (rationalVector p X) (T (rationalVector p Y))
      map_add' := by intro T U; simp [standardPair]; ring
      map_smul' := by intro s T; simp [standardPair]; ring }
  have powadj (n : ℕ) (U V : Fin 4 → ℤ_[p]) :
      standardPair (M^n *ᵥ U) V = standardPair U (N^n *ᵥ V) := by
    induction n generalizing V with
    | zero => simp
    | succ n ih =>
      rw [pow_succ' M,pow_succ N,← mulVec_mulVec,adj,ih,mulVec_mulVec]
  have eq (n : ℕ) : L (rationalOperator p M ^ n) = R (rationalOperator p N ^ n) := by
    change standardPair ((rationalRing p M ^ n) (rationalVector p X)) (rationalVector p Y) =
      standardPair (rationalVector p X) ((rationalRing p N ^ n) (rationalVector p Y))
    rw [← map_pow,← map_pow]
    change standardPair (rationalOperator p (M^n) (rationalVector p X)) (rationalVector p Y) =
      standardPair (rationalVector p X) (rationalOperator p (N^n) (rationalVector p Y))
    rw [rationalOperator_apply,rationalOperator_apply,rational_pair,rational_pair,powadj]
  have a := (expSeries_hasSum_exp_of_mem_ball' _ sm).map L L.continuous_of_finiteDimensional
  have b := (expSeries_hasSum_exp_of_mem_ball' _ sn).map R R.continuous_of_finiteDimensional
  simp only [Function.comp_def,map_smul,eq] at a b
  exact a.unique b

end Q473Plus.Surface
