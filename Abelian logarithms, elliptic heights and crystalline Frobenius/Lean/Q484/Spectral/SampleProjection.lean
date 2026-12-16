import Q484.Spectral.SampleGlobal

namespace Q484.Spectral

open scoped ComplexConjugate

theorem gaussian_projection_two (L : ℕ) (p : Polynomial GaussianInt) :
    (gaussianEval gaussianPlus L 2 p).re =
      ∑ i ∈ gaussianSupport L p, (gaussianRealCoeff L p i : ℝ) * (2 : ℝ) ^ i := by
  rw [gaussianEval_expansion _ _ _ (by norm_num), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : (2 : ℂ) ^ i = (((2 : ℝ) ^ i : ℝ) : ℂ) := by simp
  rw [h, Complex.mul_re]
  have hg (a : GaussianInt) : (gaussianPlus a).re = (a.re : ℝ) := by
    change ((a.re : ℂ) + a.im * Complex.I).re = _
    simp
  rw [Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, hg]
  rfl

variable {J κ : Type*} [Fintype J] [Fintype κ]

noncomputable def gaussianSampleArray (L : ℕ) (p : κ → Polynomial GaussianInt) :
    EuclideanSpace ℂ κ := WithLp.toLp 2 (fun j => gaussianEval gaussianPlus L 2 (p j))

/-- Projecting the full complex discrepancy to the real coordinates is
contractive. No reality condition on the individual summands is needed. -/
theorem sample_real_projection (L : ℕ) (p : J → κ → Polynomial GaussianInt)
    (A : J → EuclideanSpace ℂ κ) (err : J → ℝ)
    (h : ∀ v, ‖A v - gaussianSampleArray L (p v)‖ ≤ err v) :
    ‖realToArray (fun j => ((∑ v, A v) j).re) -
      realToArray (fun j => ∑ k ∈ gaussianSupport L (∑ v, p v j),
        (gaussianRealCoeff L (∑ v, p v j) k : ℝ) * (2 : ℝ) ^ k)‖ ≤ ∑ v, err v := by
  have hs : (∑ v, gaussianSampleArray L (p v)) =
      gaussianSampleArray L (fun j => ∑ v, p v j) := by
    ext j
    simp [gaussianSampleArray, gaussianEval, map_sum, Finset.mul_sum]
  have hsum := (norm_sum_le Finset.univ (fun v => A v - gaussianSampleArray L (p v))).trans
    (Finset.sum_le_sum (fun v _ => h v))
  rw [Finset.sum_sub_distrib, hs] at hsum
  refine le_trans ?_ hsum
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  refine Finset.sum_le_sum fun j _ => ?_
  apply pow_le_pow_left₀ (norm_nonneg _)
  have bound := Complex.abs_re_le_norm
    ((∑ v, A v) j - gaussianEval gaussianPlus L 2 (∑ v, p v j))
  simpa only [PiLp.sub_apply, realToArray, gaussianSampleArray, WithLp.ofLp_toLp,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, Complex.sub_re,
    gaussian_projection_two] using bound

/-- The input needed by sampleGlobal when paired samples have real sum. -/
theorem sample_projection_budget (L : ℕ) (p : J → κ → Polynomial GaussianInt)
    (A : J → EuclideanSpace ℂ κ) (target : EuclideanSpace ℂ κ) (err : J → ℝ) (η : ℝ)
    (h : ∀ v, ‖A v - gaussianSampleArray L (p v)‖ ≤ err v)
    (hsum : target = ∑ v, A v) (hreal : ∀ j, (target j).im = 0)
    (hbudget : ∑ v, err v ≤ η) :
    ‖target - realToArray (fun j => ∑ k ∈ gaussianSupport L (∑ v, p v j),
        (gaussianRealCoeff L (∑ v, p v j) k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η := by
  have eq : realToArray (fun j => ((∑ v, A v) j).re) = target := by
    rw [← hsum]
    ext j
    apply Complex.ext
    · rfl
    · exact (hreal j).symm
  have bound := sample_real_projection L p A err h
  rw [eq] at bound
  exact bound.trans hbudget

theorem sample_sum_real (A : J → EuclideanSpace ℂ κ) (pair : Equiv.Perm J)
    (h : ∀ v j, A (pair v) j = conj (A v j)) :
    ∀ j, ((∑ v, A v) j).im = 0 := by
  intro j
  have eq : (∑ v, A v j) = conj (∑ v, A v j) := by
    rw [map_sum]
    exact (Equiv.sum_comp pair (fun v => A v j)).symm.trans
      (Finset.sum_congr rfl fun v _ => h v j)
  have e := congrArg Complex.im eq
  rw [Complex.conj_im] at e
  have zero : (∑ v, A v j).im = 0 := by linarith
  simpa using zero

end Q484.Spectral
