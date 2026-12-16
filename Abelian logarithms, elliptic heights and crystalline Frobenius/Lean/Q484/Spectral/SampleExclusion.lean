import Q484.Spectral.SampleGaussian
import Q484.Spectral.LaurentNodes
import Q484.Spectral.GroupedExclusion

namespace Q484.Spectral
open Real NumberField
open scoped Classical

theorem sampleExclusion {K Ω J : Type*} [Fintype J] [Nonempty J] [Field K] [NumberField K]
    (L : ℕ) [Nonempty Ω]
    (s d t : ℕ) (hd : 0 < d) (diam a U γ : ℝ) (ha : 0 < a)
    (φ : Ω → SiteTensor s d t → ℝ)
    (ψ : Ω → (((i : ChainSites s) → ((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) → ℂ) → ℝ)
    (unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a)
    (X : ChainEntries s d t → K) (p : J → ChainEntries s d t → Polynomial GaussianInt)
    (b q : ℕ) (hb : 0 < (b : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y)
    (localX : ∀ j, ∀ M : Ideal (RingOfIntegers K), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set K) (X j))
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / log 2) * tol + D⁻¹ < 1)
    (hu : 2 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (N : ℕ) (hL : L ≤ 2 ^ N) (hJ : Fintype.card J ≤ 2 ^ N) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2)
    (hp : ∀ j, (∑ v, p v j).natDegree ≤ 2*L)
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) :
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    frob (Y - Z - G) ≤ tol → 
    (∀ ω j k v, φ ω (signedEvaluation (p v) L (laurentNodes L j) k) ≤ exp ((w - t * γ / 2) * log 2 / a)) →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro Y Z G A w herr cost size small
  obtain ⟨T, decomp, bound⟩ := sampleGaussian p L b hp (laurentNodes L)
    (laurentNodes_injective L) (laurentNodes_ne_zero L) φ scalar _ cost
  exact groupedExclusion s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X (fun j => gaussianSupport L (∑ v, p v j)) (fun j => gaussianRealCoeff L (∑ v, p v j)) b q hb hq R frac localX tol D hD hbig htol hsmall (by linarith only [hu]) ht hg
    (sampleNodes_budget hL hJ ha.le hu haU hN)
    T herr decomp bound size small

end Q484.Spectral
