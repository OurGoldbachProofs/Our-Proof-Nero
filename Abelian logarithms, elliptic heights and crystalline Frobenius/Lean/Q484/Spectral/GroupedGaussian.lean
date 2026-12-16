import Q484.Spectral.GroupedLaurent
import Q484.Spectral.GaussianLaurent

namespace Q484.Spectral
open scoped Classical

variable {s d t : ℕ}

noncomputable def signedEvaluation (p : ChainEntries s d t → Polynomial GaussianInt)
    (L : ℕ) (x : ℂ) (b : Bool) : SiteTensor s d t := fun y =>
  gaussianEval (if b then gaussianPlus else gaussianMinus) L x (p ((groupLegs s d t).symm y))

/-- Keep both conjugate coefficient embeddings as separate summands.
This counts twice the number of interpolation nodes in the spectral bound. -/
theorem groupedGaussian {Ω : Type*} (p : ChainEntries s d t → Polynomial GaussianInt)
    (L m : ℕ) (hp : ∀ j, (p j).natDegree ≤ 2*L)
    (x : Fin (2*L+1) → ℂ) (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0)
    (φ : Ω → SiteTensor s d t → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ φ ω V)
    (B : ℝ) (cost : ∀ ω j b, φ ω (signedEvaluation p L (x j) b) ≤ B) :
    ∃ T : Fin (2*L+1) × Bool → SiteTensor s d t,
      grouped s d t (fun j => dyadicTrunc (gaussianSupport L (p j))
        (gaussianRealCoeff L (p j)) m) = ∑ j, T j ∧
      ∀ ω j, φ ω (T j) ≤ B := by
  obtain ⟨w, hw⟩ := gaussianInterpolate L m x hx hn
  refine ⟨fun j => (w j.1 / 2) • signedEvaluation p L (x j.1) j.2, ?_, ?_⟩
  · funext y
    rw [Finset.sum_apply, Fintype.sum_prod_type]
    unfold grouped
    rw [hw _ (hp _)]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [Fintype.sum_bool, Pi.smul_apply, smul_eq_mul, signedEvaluation,
      ite_true, Bool.false_eq_true, ite_false]
    ring
  · intro ω j
    exact (spectral_smul_le (w j.1 / 2) _ (φ ω) (mono ω)).trans (cost ω j.1 j.2)

end Q484.Spectral
