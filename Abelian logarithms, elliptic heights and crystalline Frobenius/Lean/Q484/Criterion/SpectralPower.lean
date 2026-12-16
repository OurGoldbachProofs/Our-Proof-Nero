import Q484.Criterion.SpectralSum

namespace Q484.Criterion

open Q484.Spectral Real Polynomial

variable {S : Type} [Fintype S] {d : S → Type}

/-- Group the n copies of each site together, preserving the site set. -/
noncomputable def sitePower (n : ℕ) (T : (∀ i, d i) → ℂ) :
    (∀ i, Fin n → d i) → ℂ :=
  fun x => ∏ j, T (fun i => x i j)

/-- The power inequality of ModelData, at a fixed system and a fixed
positive power. The natural-log coefficient is the diameter divided by log 2. -/
theorem modelPower [∀ i, Fintype (d i)] (n e : ℕ) (hn : 0 < n)
    (φ : ((∀ i, d i) → ℂ) → ℝ)
    (χ : ((∀ i, Fin n → d i) → ℂ) → ℝ)
    (ψ : ((∀ i, Fin (n * e + 1) × (Fin n → d i)) → ℂ) → ℝ)
    (mult : ∀ T, χ (sitePower n T) = (φ T) ^ n)
    (mono : ∀ (A : ∀ i, Matrix (Fin n → d i)
      (Fin (n * e + 1) × (Fin n → d i)) ℂ) V, χ (contractSites A V) ≤ ψ V)
    (add : ∀ U, ψ (blockTensor U) = ∑ j, χ (U j))
    (nonneg : ∀ x, 0 ≤ χ x)
    (scalar : ∀ (c : ℂ) x, χ (c • x) ≤ χ x)
    (D base : ℝ) (hD : 0 < D) (hb : 0 ≤ base)
    (p : (∀ i, d i) → ℂ[X]) (v c : Fin (n * e + 1) → ℂ)
    (hv : ∀ i, D * (log (φ (fun j => (p j).eval (v i))) / log 2) ≤ base)
    (he : ∀ x : Fin n → (∀ i, d i), (∏ j, (p (x j)).eval 0) =
      ∑ i, c i * ∏ j, (p (x j)).eval (v i)) :
    (n : ℝ) * (D * (log (φ (fun j => (p j).eval 0)) / log 2)) ≤
      n * base + (D / log 2) * log ((n : ℝ) * e + 1) := by
  have cost (T : (∀ i, d i) → ℂ) :
      D * (log (χ (sitePower n T)) / log 2) =
        (n : ℝ) * (D * (log (φ T) / log 2)) := by
    rw [mult, Real.log_pow]
    ring
  have eq : sitePower n (fun j => (p j).eval 0) =
      ∑ i, c i • sitePower n (fun j => (p j).eval (v i)) := by
    funext x
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, sitePower]
    exact he (fun j i => x i j)
  have hlog : 0 ≤ log ((n : ℝ) * e + 1) :=
    Real.log_nonneg (le_add_of_nonneg_left (by positivity))
  rw [← cost, eq]
  refine modelSumBound χ ψ mono add nonneg scalar D ((n : ℝ) * base)
    ((D / log 2) * log ((n : ℝ) * e + 1)) hD ?_ ?_ c
    (fun i => sitePower n (fun j => (p j).eval (v i))) ?_
  · exact add_nonneg (mul_nonneg (Nat.cast_nonneg _) hb)
      (mul_nonneg (div_nonneg hD.le (Real.log_nonneg (by norm_num))) hlog)
  · rw [Fintype.card_fin, Nat.cast_add, Nat.cast_mul, Nat.cast_one]
    exact le_of_eq (by ring)
  · intro i
    rw [cost]
    exact mul_le_mul_of_nonneg_left (hv i) (Nat.cast_pos.mpr hn).le

end Q484.Criterion
