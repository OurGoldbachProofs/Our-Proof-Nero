import Q484.Spectral.ATG
import Q484.Spectral.LaurentError
import Q484.Spectral.SampleTraceError
import Q484.Spectral.GlobalTraceError

namespace Q484.Spectral

variable {κ : Type*} [Fintype κ]

noncomputable def realToArray (Y : κ → ℝ) : EuclideanSpace ℂ κ :=
  WithLp.toLp 2 (fun i => (Y i : ℂ))

omit [Fintype κ] in
theorem realToArray_sub (Y Z : κ → ℝ) :
    realToArray (Y - Z) = realToArray Y - realToArray Z := by
  ext i
  simp [realToArray]

theorem realToArray_norm (Y : κ → ℝ) : ‖realToArray Y‖ = frob Y := by
  rw [EuclideanSpace.norm_eq]
  simp [realToArray, frob, sq_abs]

/- §13, lines 4781–4802. The complex approximation need not be real.
The rounded Laurent coefficients are integers after conjugate pairing. -/
theorem complex_to_dyadic_error (Y G : κ → ℝ) (Z : EuclideanSpace ℂ κ)
    (s : κ → Finset ℤ) (c : κ → ℤ → ℤ) (m : ℕ) (δ η : ℝ)
    (htrace : ‖realToArray Y - realToArray G - Z‖ ≤ δ)
    (hround : ‖Z - realToArray (fun j => ∑ i ∈ s j,
      (c j i : ℝ) * (2 : ℝ) ^ i)‖ ≤ η) :
    frob (Y - (fun j => dyadicTrunc (s j) (c j) m) - G) ≤
      δ + η + Real.sqrt ((∑ j, (∑ i ∈ s j, |(c j i : ℝ)|) ^ 2) /
        (2 ^ (m + 1)) ^ 2) := by
  let L := fun j => ∑ i ∈ s j, (c j i : ℝ) * (2 : ℝ) ^ i
  let D := fun j => dyadicTrunc (s j) (c j) m
  have he : realToArray (Y - D - G) =
      (realToArray Y - realToArray G - Z) + (Z - realToArray L) +
      realToArray (L - D) := by
    simp only [realToArray_sub]
    abel
  rw [← realToArray_norm, he]
  refine (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add htrace hround)) ?_)
  rw [realToArray_norm]
  exact Real.sqrt_le_sqrt (dyadicTrunc_frobenius_sq Finset.univ s c m)

theorem trace_to_dyadic_error {K : Type*} [Field K] [NumberField K]
    (Y : κ → ℝ) (X : κ → K) (Z : EuclideanSpace ℂ κ)
    (s : κ → Finset ℤ) (c : κ → ℤ → ℤ) (m : ℕ) (δ η : ℝ)
    (htrace : ‖realToArray Y -
      (WithLp.toLp 2 (fun j => (Algebra.trace ℚ K (X j) : ℂ)) :
        EuclideanSpace ℂ κ) - Z‖ ≤ δ)
    (hround : ‖Z - realToArray (fun j => ∑ i ∈ s j,
      (c j i : ℝ) * (2 : ℝ) ^ i)‖ ≤ η) :
    frob (Y - (fun j => dyadicTrunc (s j) (c j) m) -
      (fun j => (Algebra.trace ℚ K (X j) : ℝ))) ≤
      δ + η + Real.sqrt ((∑ j, (∑ i ∈ s j, |(c j i : ℝ)|) ^ 2) /
        (2 ^ (m + 1)) ^ 2) := by
  refine complex_to_dyadic_error Y _ Z s c m δ η ?_ hround
  simpa only [realToArray, Complex.ofReal_ratCast] using htrace

theorem sample_trace_to_dyadic {K J : Type*} [Field K] [NumberField K]
    (Y : κ → ℝ) (A : κ → K) (t : Finset J) (liftCoeff : J → K) (T : J → κ → K)
    (Z : (K →ₐ[ℚ] ℂ) → J → EuclideanSpace ℂ κ)
    (s : κ → Finset ℤ) (c : κ → ℤ → ℤ) (m : ℕ) (δ L ε η : ℝ)
    (hmain : ‖realToArray Y - ∑ σ : K →ₐ[ℚ] ℂ,
      (WithLp.toLp 2 (fun j => σ (A j)) : EuclideanSpace ℂ κ)‖ ≤ δ)
    (hc : ∀ σ : K →ₐ[ℚ] ℂ, ∀ j ∈ t, ‖σ (liftCoeff j)‖ ≤ L)
    (hd : ∀ σ : K →ₐ[ℚ] ℂ, ∀ j ∈ t,
      ‖(WithLp.toLp 2 (fun k => σ (T j k)) : EuclideanSpace ℂ κ) - Z σ j‖ ≤ ε)
    (hround : ‖(∑ σ : K →ₐ[ℚ] ℂ, ∑ j ∈ t, σ (liftCoeff j) • Z σ j) -
      realToArray (fun j => ∑ i ∈ s j, (c j i : ℝ) * (2 : ℝ) ^ i)‖ ≤ η) :
    frob (Y - (fun j => dyadicTrunc (s j) (c j) m) -
      (fun k => (Algebra.trace ℚ K (A k - ∑ j ∈ t, liftCoeff j * T j k) : ℝ))) ≤
      δ + Fintype.card (K →ₐ[ℚ] ℂ) * (t.card * (L * ε)) + η +
      Real.sqrt ((∑ j, (∑ i ∈ s j, |(c j i : ℝ)|) ^ 2) / (2 ^ (m + 1)) ^ 2) := by
  classical
  let main := fun σ : K →ₐ[ℚ] ℂ =>
    (WithLp.toLp 2 (fun j => σ (A j)) : EuclideanSpace ℂ κ)
  let sample := fun (σ : K →ₐ[ℚ] ℂ) (j : J) =>
    (WithLp.toLp 2 (fun k => σ (T j k)) : EuclideanSpace ℂ κ)
  have ht : (WithLp.toLp 2 (fun k =>
      (Algebra.trace ℚ K (A k - ∑ j ∈ t, liftCoeff j * T j k) : ℂ)) : EuclideanSpace ℂ κ) =
      ∑ σ : K →ₐ[ℚ] ℂ, (main σ - ∑ j ∈ t, σ (liftCoeff j) • sample σ j) := by
    ext k
    change algebraMap ℚ ℂ (Algebra.trace ℚ K (A k - ∑ j ∈ t, liftCoeff j * T j k)) = _
    rw [trace_eq_sum_embeddings ℂ]
    simp [main, sample, map_sum]
  refine trace_to_dyadic_error Y (fun k => A k - ∑ j ∈ t, liftCoeff j * T j k)
    _ s c m _ η ?_ hround
  rw [ht]
  exact sample_trace_error Finset.univ t _ main (fun σ j => σ (liftCoeff j))
    sample Z δ L ε hmain (fun σ _ => hc σ) (fun σ _ => hd σ)

end Q484.Spectral
