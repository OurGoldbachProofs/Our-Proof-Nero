import Q484.Spectral.GaugeChain

namespace Q484.Spectral

/- Paper lines 4890–4894. The two side factors may come from different
times. Only one inverse identity on each side is needed. -/
variable {K : Type*} [Field K]

theorem gaugeRank_eq {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ]
    (C : Matrix ι κ K) (L L' : Matrix ι ι K) (R R' : Matrix κ κ K)
    (hL : L' * L = 1) (hR : R * R' = 1) :
    (L * C * R).rank = C.rank := by
  apply le_antisymm
  · exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)
  · have recover : L' * (L * C * R) * R' = C := by
      rw [← Matrix.mul_assoc L' _ R, ← Matrix.mul_assoc L' L C,
        hL, Matrix.one_mul, Matrix.mul_assoc, hR, Matrix.mul_one]
    calc
      C.rank = (L' * (L * C * R) * R').rank := congrArg Matrix.rank recover.symm
      _ ≤ (L * C * R).rank :=
        (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

theorem gaugeCorrection_rank {r B : ℕ} (x : K) (hx : x ≠ 0) (k : ℕ)
    (C : Matrix (Fin r × Fin B) (Fin r × Fin B) K) :
    (Matrix.diagonal (fun u : Fin r × Fin B => (gaugeWeight x ((k : ℤ)+1) u)⁻¹) *
      C * Matrix.diagonal (gaugeWeight x k)).rank = C.rank := by
  exact gaugeRank_eq C _ (Matrix.diagonal (gaugeWeight x ((k : ℤ)+1))) _
    (Matrix.diagonal (fun u => (gaugeWeight x k u)⁻¹))
    (gaugeWeight_inverse x hx ((k : ℤ)+1)) (gaugeWeight_inverse x hx k)

end Q484.Spectral
