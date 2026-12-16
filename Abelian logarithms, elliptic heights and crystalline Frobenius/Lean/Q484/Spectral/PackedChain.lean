import Q484.Spectral.Assignment
import Q484.Spectral.GaugeChain

namespace Q484.Spectral

open Matrix

variable {K ι μ α β : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype μ] [DecidableEq μ]

/- The initial projection handles the empty product, where the ambient identity
is not the extension by zero of the active identity. -/
theorem padded_chain_projection (e : ℕ → (ι ↪ μ)) (M : ℕ → Matrix ι ι K)
    (P : ℕ → Matrix μ μ K) (n : ℕ)
    (h : ∀ j < n, P j = padMatrix (e (j+1)) (e j) (M j)) :
    gaugeProduct P n * padMatrix (e 0) (e 0) (1 : Matrix ι ι K) =
      padMatrix (e n) (e 0) (gaugeProduct M n) := by
  induction n with
  | zero => rw [gaugeProduct, Matrix.one_mul, gaugeProduct]
  | succ n ih =>
    rw [gaugeProduct, Matrix.mul_assoc, ih (fun j hj => h j (by omega)),
      h n (by omega), padMatrix_mul, gaugeProduct]

theorem padded_chain_endpoints (e : ℕ → (ι ↪ μ)) (M : ℕ → Matrix ι ι K)
    (P : ℕ → Matrix μ μ K) (n : ℕ)
    (h : ∀ j < n, P j = padMatrix (e (j+1)) (e j) (M j))
    (L : Matrix α ι K) (R : Matrix ι β K) :
    (L * (paddingMatrix K (e n))ᵀ) * gaugeProduct P n * (paddingMatrix K (e 0) * R) =
      L * gaugeProduct M n * R := by
  have hp := padded_chain_projection e M P n h
  unfold padMatrix at hp
  rw [Matrix.mul_one] at hp
  have hm := congrArg (fun X : Matrix μ μ K => X * paddingMatrix K (e 0)) hp
  simp only [Matrix.mul_assoc, padding_retract, Matrix.mul_one] at hm
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gaugeProduct P n), hm, Matrix.mul_assoc,
    ← Matrix.mul_assoc (paddingMatrix K (e n))ᵀ, padding_retract, Matrix.one_mul]

def chainPacking (ι : Type*) (A r s : ℕ) (hr : 0 < r) (j : ℕ) :=
  packingWithCopies ι A r s (min j s) hr (min_le_right _ _)

/-- Lines 4870–4886. At zero the corrected chain with padded endpoints
recovers the original, for every chain length and arbitrary corrections. -/
theorem packedChain_zero {A r s : ℕ} (hr : 0 < r)
    (c : ℕ → Fin A → Matrix ι ι K)
    (C : ℕ → Matrix (Fin A × ι) (Fin A × ι) K)
    (L : Matrix α (Fin A × ι) K) (R : Matrix (Fin A × ι) β K) :
    let e := chainPacking ι A r s hr
    (L * (paddingMatrix K (e s))ᵀ) *
      gaugeProduct (fun j => (blockGauge r s j (c j)).map (Polynomial.eval 0) +
        padMatrix (e (j+1)) (e j) (C j)) s * (paddingMatrix K (e 0) * R) =
      L * gaugeProduct (fun j => assignedBlocks (c j) + C j) s * R := by
  intro e
  apply padded_chain_endpoints e (fun j => assignedBlocks (c j) + C j)
  intro j hj
  have he (k : ℕ) (hk : k ≤ s) : e k = packingWithCopies ι A r s k hr hk := by
    dsimp only [e, chainPacking]
    simp only [min_eq_left hk]
  rw [blockGauge_zero hr hj, he (j+1) hj, he j (by omega)]
  unfold padMatrix
  rw [Matrix.mul_add, Matrix.add_mul]

end Q484.Spectral
