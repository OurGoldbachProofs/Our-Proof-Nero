import Q473Plus.Surface.ScalarSplit
import Q473Plus.Surface.PairExp

namespace Q473Plus.Surface
open NormedSpace Matrix
variable {p : ℕ} [Fact p.Prime]

theorem scalar_exp_pair (s : ℤ_[p]) (A B X Y : Fin 4 → ℚ_[p]) (unit : standardPair A B = 1) :
    standardPair X (exp (s • (1 : SurfaceEnd p)) Y) =
      standardPair A (exp (s • (1 : SurfaceEnd p)) B) * standardPair X Y := by
  let U : Fin 4 → ℚ_[p] := ![1,0,0,0]
  let T := exp (s • (1 : SurfaceEnd p))
  have scalar (V : Fin 4 → ℚ_[p]) : T V = T U 0 • V := by
    let M : SurfaceEnd p := (ContinuousLinearMap.proj (0 : Fin 4) :
      (Fin 4 → ℚ_[p]) →L[ℚ_[p]] ℚ_[p]).smulRight V
    have comm : M * T = T * M := (scalar_commute M s).exp_right.eq
    have eq := congrArg (fun R : SurfaceEnd p => R U) comm
    change T U 0 • V = T (U 0 • V) at eq
    simpa [U] using eq.symm
  change standardPair X (T Y) = standardPair A (T B) * standardPair X Y
  have aux (P Q : Fin 4 → ℚ_[p]) : standardPair P (T Q) = T U 0 * standardPair P Q := by
    rw [scalar Q]
    simp [standardPair]
    ring
  rw [aux,aux,unit,mul_one]

theorem exp_sim_pair (M N W : Matrix (Fin 4) (Fin 4) ℤ_[p])
    (adj : ∀ X Y, standardPair (M *ᵥ X) Y = standardPair X (N *ᵥ Y))
    (s : ℤ_[p]) (sum : N + M = s • (1 : Matrix (Fin 4) (Fin 4) ℤ_[p]))
    (sm : rationalOperator p M ∈ Metric.eball 0 (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (sn : rationalOperator p N ∈ Metric.eball 0 (expSeries ℚ_[p] (SurfaceEnd p)).radius)
    (val : exp (rationalOperator p M) = rationalOperator p W) :
    ∃ μ : ℤ_[p], ∀ X Y, standardPair (W *ᵥ X) (W *ᵥ Y) = μ * standardPair X Y := by
  have eq : rationalOperator p N + rationalOperator p M = s • (1 : SurfaceEnd p) := by
    rw [← map_add,sum,map_smul,rationalOperator_one]
  have comm : Commute (rationalOperator p N) (rationalOperator p M) := by
    rw [show rationalOperator p N = s • (1 : SurfaceEnd p) - rationalOperator p M from
      eq_sub_of_add_eq eq]
    exact (scalar_commute _ _).symm.sub_left (Commute.refl _)
  have tr (X Y : Fin 4 → ℤ_[p]) :
      algebraMap ℤ_[p] ℚ_[p] (standardPair (W *ᵥ X) (W *ᵥ Y)) =
      standardPair (rationalVector p X) (exp (s • (1 : SurfaceEnd p)) (rationalVector p Y)) := by
    rw [← rational_pair,← rationalOperator_apply,← val,pair_exp M N adj sm sn,
      ← rationalOperator_apply,← val,← eq,exp_add_of_commute_of_mem_ball comm sn sm]
    rfl
  let A : Fin 4 → ℤ_[p] := ![1,0,0,0]
  let B : Fin 4 → ℤ_[p] := ![0,0,1,0]
  have unit : standardPair (rationalVector p A) (rationalVector p B) = 1 := by
    rw [rational_pair,show standardPair A B = 1 by simp [A,B,standardPair],map_one]
  refine ⟨standardPair (W *ᵥ A) (W *ᵥ B),?_⟩
  intro X Y
  apply Subtype.ext
  change algebraMap ℤ_[p] ℚ_[p] (standardPair (W *ᵥ X) (W *ᵥ Y)) =
    algebraMap ℤ_[p] ℚ_[p] (standardPair (W *ᵥ A) (W *ᵥ B) * standardPair X Y)
  rw [map_mul,tr,tr,← rational_pair]
  exact scalar_exp_pair s _ _ _ _ unit

end Q473Plus.Surface

