import Q484.Spectral.Identity

namespace Q484.Spectral

/-- The absolute error conversion in FW Lemma 3.2, pp. 8–9.
The index set may be empty. -/
theorem absError_sq_le {ι : Type*} [Fintype ι] (e : ι → ℝ) :
    (∑ i, |e i|) ^ 2 ≤ (Fintype.card ι : ℝ) * ∑ i, (e i) ^ 2 := by
  simpa [sq_abs] using
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : ι => (1 : ℝ)) (fun i => |e i|)

theorem absError_le {ι : Type*} [Fintype ι] (e : ι → ℝ) :
    (∑ i, |e i|) ≤ Real.sqrt (Fintype.card ι) * Real.sqrt (∑ i, (e i) ^ 2) := by
  have h := Real.sqrt_le_sqrt (absError_sq_le e)
  rw [Real.sqrt_sq (Finset.sum_nonneg fun _ _ => abs_nonneg _),
      Real.sqrt_mul (by positivity : (0 : ℝ) ≤ Fintype.card ι)] at h
  exact h

theorem chainEntries_absError_le {s d t : ℕ} (e : ChainEntries s d t → ℝ)
    {ε : ℝ} (h : Real.sqrt (∑ i, (e i) ^ 2) ≤ ε) :
    (∑ i, |e i|) ≤ Real.sqrt ((((2 : ℝ) ^ s) ^ 3 * (d : ℝ) ^ 2) ^ t) * ε := by
  have h₁ := (absError_le e).trans (mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg _))
  rw [chainEntries_card] at h₁
  push_cast at h₁
  exact h₁

end Q484.Spectral
