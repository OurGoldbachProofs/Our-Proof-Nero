import Q484.Spectral.GroupedCost
import Q484.Spectral.LaurentInterpolate
import Q484.Spectral.ScalarCost

namespace Q484.Spectral
open scoped Classical

variable {s d t : ℕ}

noncomputable def siteEvaluation (support : ChainEntries s d t → Finset ℤ)
    (c : ChainEntries s d t → ℤ → ℤ) (z : ℂ) : SiteTensor s d t := fun x =>
  let j := (groupLegs s d t).symm x
  ∑ i ∈ support j, (c j i : ℂ) * z ^ i

theorem groupedLaurent {Ω : Type*} (support : ChainEntries s d t → Finset ℤ)
    (c : ChainEntries s d t → ℤ → ℤ) (L m : ℕ)
    (hs : ∀ j, ∀ i ∈ support j, -(L : ℤ) ≤ i ∧ i ≤ L)
    (x : Fin (2 * L + 1) → ℂ) (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0)
    (φ : Ω → SiteTensor s d t → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ φ ω V)
    (B : ℝ) (cost : ∀ ω j, φ ω (siteEvaluation support c (x j)) ≤ B) :
    ∃ T : Fin (2 * L + 1) → SiteTensor s d t,
      grouped s d t (fun j => dyadicTrunc (support j) (c j) m) = ∑ j, T j ∧
      ∀ ω j, φ ω (T j) ≤ B := by
  obtain ⟨w, hw⟩ := dyadicTrunc_interpolate L m x hx hn
  refine ⟨fun j => w j • siteEvaluation support c (x j), ?_, ?_⟩
  · funext y
    rw [Finset.sum_apply]
    exact hw _ _ (hs ((groupLegs s d t).symm y))
  · intro ω j
    exact (spectral_smul_le (w j) _ (φ ω) (mono ω)).trans (cost ω j)

end Q484.Spectral
