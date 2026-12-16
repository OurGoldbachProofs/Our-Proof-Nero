import Q484.Spectral.GroupedGaussian

namespace Q484.Spectral
open scoped Classical
variable {s d t : ℕ} {J : Type*} [Fintype J]

theorem signedEvaluation_sum (p : J → ChainEntries s d t → Polynomial GaussianInt)
    (L : ℕ) (z : ℂ) (b : Bool) :
    signedEvaluation (fun i => ∑ j, p j i) L z b = ∑ j, signedEvaluation (p j) L z b := by
  funext y
  simp only [Finset.sum_apply, signedEvaluation, gaussianEval, map_sum, Finset.mul_sum]

/-- Each sample may use its own chain, including its own scalar coefficient.
The outer sum is taken after the individual tensor powers. -/
theorem sampleGaussian {Ω : Type*} (p : J → ChainEntries s d t → Polynomial GaussianInt)
    (L m : ℕ) (hp : ∀ i, (∑ j, p j i).natDegree ≤ 2*L)
    (x : Fin (2*L+1) → ℂ) (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0)
    (φ : Ω → SiteTensor s d t → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ φ ω V)
    (B : ℝ) (cost : ∀ ω i b j, φ ω (signedEvaluation (p j) L (x i) b) ≤ B) :
    ∃ T : (Fin (2*L+1) × Bool) × J → SiteTensor s d t,
      grouped s d t (fun i => dyadicTrunc (gaussianSupport L (∑ j, p j i))
        (gaussianRealCoeff L (∑ j, p j i)) m) = ∑ j, T j ∧
      ∀ ω j, φ ω (T j) ≤ B := by
  obtain ⟨w, hw⟩ := gaussianInterpolate L m x hx hn
  let V : Fin (2*L+1) × Bool → SiteTensor s d t :=
    fun k => (w k.1 / 2) • signedEvaluation (fun i => ∑ j, p j i) L (x k.1) k.2
  refine ⟨fun k => (w k.1.1 / 2) • signedEvaluation (p k.2) L (x k.1.1) k.1.2, ?_, ?_⟩
  · rw [Fintype.sum_prod_type]
    trans ∑ k, V k
    · funext y
      rw [Finset.sum_apply, Fintype.sum_prod_type]
      unfold grouped
      rw [hw _ (hp _)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [V, Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, signedEvaluation,
        ite_true, Bool.false_eq_true, ite_false]
      ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      unfold V
      rw [signedEvaluation_sum, Finset.smul_sum]
  · intro ω k
    exact (spectral_smul_le (w k.1.1 / 2) _ (φ ω) (mono ω)).trans (cost ω k.1.1 k.1.2 k.2)

end Q484.Spectral
