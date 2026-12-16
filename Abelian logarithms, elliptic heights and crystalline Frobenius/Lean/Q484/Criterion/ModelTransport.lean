import Q484.Spectral.Assignment
import Q484.Spectral.GaugeChain

namespace Q484.Criterion

open Q484.Spectral
open scoped Matrix

variable {K ι μ α β : Type*} [Field K] [Fintype ι] [DecidableEq ι]
  [Fintype μ] [DecidableEq μ]

/- Lines 4865–4886. Keep the initial inclusion on the right throughout
the induction so that the empty product also satisfies the identity. -/
theorem transport_chain (e : ℕ → (ι ↪ μ)) (M : ℕ → Matrix ι ι K)
    (P : ℕ → Matrix μ μ K) (s : ℕ)
    (step : ∀ j, j + 1 ≤ s → P j = padMatrix (e (j+1)) (e j) (M j)) :
    gaugeProduct P s * paddingMatrix K (e 0) =
      paddingMatrix K (e s) * gaugeProduct M s := by
  induction s with
  | zero => simp [gaugeProduct]
  | succ n ih =>
    rw [gaugeProduct, Matrix.mul_assoc, ih (fun j hj => step j (by omega)),
      step n le_rfl, padMatrix, gaugeProduct]
    simp only [Matrix.mul_assoc]
    rw [← Matrix.mul_assoc (paddingMatrix K (e n))ᵀ (paddingMatrix K (e n)),
      padding_retract, Matrix.one_mul]

theorem transport_endpoints (e : ℕ → (ι ↪ μ)) (M : ℕ → Matrix ι ι K)
    (P : ℕ → Matrix μ μ K) (s : ℕ)
    (step : ∀ j, j + 1 ≤ s → P j = padMatrix (e (j+1)) (e j) (M j))
    (L : Matrix α ι K) (R : Matrix ι β K) :
    (L * (paddingMatrix K (e s))ᵀ) * gaugeProduct P s *
      (paddingMatrix K (e 0) * R) = L * gaugeProduct M s * R := by
  simp only [Matrix.mul_assoc]
  rw [← Matrix.mul_assoc (gaugeProduct P s), transport_chain e M P s step,
    Matrix.mul_assoc (paddingMatrix K (e s)),
    ← Matrix.mul_assoc (paddingMatrix K (e s))ᵀ, padding_retract, Matrix.one_mul]

def transportEmbedding (ι : Type*) (A r s : ℕ) (hr : 0 < r) (j : ℕ) :
    (Fin A × ι) ↪ ((Fin r × Fin (packingBound A r s)) × ι) :=
  packingWithCopies ι A r s (min j s) hr (min_le_right _ _)

theorem block_chain_at_zero {A r s : ℕ} (hr : 0 < r)
    (c : ℕ → Fin A → Matrix ι ι K)
    (C : ℕ → Matrix (Fin A × ι) (Fin A × ι) K)
    (L : Matrix α (Fin A × ι) K) (R : Matrix (Fin A × ι) β K) :
    let e := transportEmbedding ι A r s hr
    (L * (paddingMatrix K (e s))ᵀ) *
      gaugeProduct (fun j => (blockGauge r s j (c j)).map (Polynomial.eval 0) +
        padMatrix (e (j+1)) (e j) (C j)) s * (paddingMatrix K (e 0) * R) =
      L * gaugeProduct (fun j => assignedBlocks (c j) + C j) s * R := by
  intro e
  apply transport_endpoints e
  intro j hj
  have he (k : ℕ) (hk : k ≤ s) : e k = packingWithCopies ι A r s k hr hk := by
    exact congrArg (fun t : {n : ℕ // n ≤ s} => packingWithCopies ι A r s t.val hr t.property)
      (show (⟨min k s, min_le_right _ _⟩ : {n : ℕ // n ≤ s}) = ⟨k, hk⟩ from
        Subtype.ext (min_eq_left hk))
  rw [blockGauge_zero hr hj, he (j+1) hj, he j (by omega)]
  simp only [padMatrix, Matrix.mul_add, Matrix.add_mul]

end Q484.Criterion
