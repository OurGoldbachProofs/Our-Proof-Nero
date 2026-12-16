import Mathlib

namespace Q484.Spectral

open Finset

variable {I E : Type*} [Fintype I] [DecidableEq I]
  [NormedAddCommGroup E] [NormedSpace ℂ E]

/-- Lines 4717–4720. Each distinguished embedding carries half the weight.
For conjugate arrays the right side is their entrywise real part. -/
theorem trace_pair_center (a b : I) (T : I → E) :
    (∑ i, ((if i = a then (1/2 : ℂ) else 0) +
      (if i = b then (1/2 : ℂ) else 0)) • T i) =
      (1/2 : ℂ) • (T a + T b) := by
  simp [add_smul, Finset.sum_add_distrib, ite_smul, smul_add]

/-- Lines 4721–4735. Take E = EuclideanSpace ℂ entries for the Frobenius
norm. Z is the approximating power on selected embeddings and zero elsewhere.
The local power error is supplied by telescoping. -/
theorem global_trace_error (a b : I) (T Z : I → E) (ξ : I → ℂ)
    (selected : Finset I) (Y : E) (δ r R M ε : ℝ)
    (hr : 0 ≤ r) (hR : 0 ≤ R) (hM : 0 ≤ M) (he : 0 ≤ ε)
    (hY : ‖Y - (1/2 : ℂ) • (T a + T b)‖ ≤ δ)
    (hsmall : ∀ i ∉ selected,
      ‖ξ i - ((if i = a then (1/2 : ℂ) else 0) +
        (if i = b then (1/2 : ℂ) else 0))‖ ≤ r)
    (hzero : ∀ i ∉ selected, Z i = 0)
    (hbound : ∀ i ∉ selected, ‖T i‖ ≤ M)
    (ha : a ∉ selected) (hb : b ∉ selected)
    (hlarge : ∀ i ∈ selected, ‖ξ i‖ ≤ R)
    (happrox : ∀ i ∈ selected, ‖T i - Z i‖ ≤ ε) :
    ‖Y - (∑ i, ξ i • T i) - (-(∑ i, ξ i • Z i))‖ ≤
      δ + Fintype.card I * (r * M + R * ε) := by
  let center := fun i : I => (if i = a then (1/2 : ℂ) else 0) +
    (if i = b then (1/2 : ℂ) else 0)
  let err := fun i => (ξ i • T i - ξ i • Z i) - center i • T i
  have localBound (i : I) : ‖err i‖ ≤ r * M + R * ε := by
    by_cases hi : i ∈ selected
    · have ia : i ≠ a := fun h => ha (h ▸ hi)
      have ib : i ≠ b := fun h => hb (h ▸ hi)
      have hc : center i = 0 := by simp [center, ia, ib]
      unfold err
      rw [hc, zero_smul, sub_zero, ← smul_sub, norm_smul]
      exact (mul_le_mul (hlarge i hi) (happrox i hi) (norm_nonneg _) hR).trans
        (le_add_of_nonneg_left (mul_nonneg hr hM))
    · unfold err
      rw [hzero i hi, smul_zero, sub_zero, ← sub_smul, norm_smul]
      exact (mul_le_mul (hsmall i hi) (hbound i hi) (norm_nonneg _) hr).trans
        (le_add_of_nonneg_right (mul_nonneg hR he))
  have hsum : ‖∑ i, err i‖ ≤ (Fintype.card I : ℝ) * (r * M + R * ε) := by
    apply (norm_sum_le _ _).trans
    simpa [mul_add] using Finset.sum_le_sum (s := Finset.univ) (fun i _ => localBound i)
  have hc : ∑ i, center i • T i = (1/2 : ℂ) • (T a + T b) :=
    trace_pair_center a b T
  have h := (norm_sub_le (Y - (1/2 : ℂ) • (T a + T b)) (∑ i, err i)).trans
    (add_le_add hY hsum)
  simp only [err, Finset.sum_sub_distrib, hc] at h
  convert h using 2
  abel

/-- Entrywise identification of the weighted embedding sum with the
trace array in the Frobenius space of complex coordinates. -/
theorem trace_array_euclidean {K J : Type*} [Field K] [NumberField K]
    [Fintype J] (ξ : K) (A : J → K) :
    (WithLp.toLp 2 (fun j => (Algebra.trace ℚ K (ξ * A j) : ℂ)) :
      EuclideanSpace ℂ J) =
      ∑ σ : K →ₐ[ℚ] ℂ, σ ξ • (WithLp.toLp 2 (fun j => σ (A j)) :
        EuclideanSpace ℂ J) := by
  classical
  ext j
  change algebraMap ℚ ℂ (Algebra.trace ℚ K (ξ * A j)) = _
  rw [trace_eq_sum_embeddings ℂ]
  simp [map_mul]

end Q484.Spectral
