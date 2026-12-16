import Q473Plus.Lie.ScaleNorm
namespace Q473Plus.Lie.Grid
variable {K : Type} [NormedField K] [IsUltrametricDist K]
    {m n : ℕ}

theorem sum_single (x : Fin n → K) :
    (∑ j, x j • (Pi.single j (1:K) : Fin n → K)) = x := by
  ext i
  simp [Finset.sum_apply,Pi.single_apply]

theorem column_bound (D : (Fin n → K) →ₗ[K] (Fin m → K)) {c : ℝ} (hc : 0 ≤ c)
    (hd : ∀ i j, ‖D (Pi.single j 1) i‖ ≤ c) (x : Fin n → K) :
    ‖D x‖ ≤ c * ‖x‖ := by
  let M : Matrix (Fin m) (Fin n) K := Matrix.of fun i j => D (Pi.single j 1) i
  have h : D x = M.mulVec x := by
    calc
      D x = D (∑ j, x j • (Pi.single j (1:K) : Fin n → K)) := congrArg D (sum_single x).symm
      _ = M.mulVec x := by
        ext i
        simp [M,Matrix.mulVec,dotProduct,Finset.sum_apply,mul_comm]
  rw [h]
  exact Triple.mulVec_bound M x hc hd

end Q473Plus.Lie.Grid
