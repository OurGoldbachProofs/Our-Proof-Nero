import Q484.Spectral.SampleExclusion
import Q484.Spectral.ExtendedNetwork

namespace Q484.Spectral
open Real NumberField
open scoped Classical

theorem sampleNetworkExclusion {K Ω J : Type*} [Fintype J] [Nonempty J] [Field K] [NumberField K]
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
    (I : J → Type) [∀ v, Fintype (I v)]
    (E : ∀ v, Fin t × I v → ExtendedSites s → Type) [∀ v r i, Fintype (E v r i)]
    (M : ∀ v, Fin (2*L+1) → Bool → ∀ i, Matrix (extendedBasis s d t i) (∀ r, E v r i) ℂ)
    (T : ∀ v, Fin (2*L+1) → Bool → ∀ r, ((i : ExtendedSites s) → E v r i) → ℂ)
    (V : J → Fin (2*L+1) → Bool → SiteTensor s d t)
    (coef : J → Fin (2*L+1) → Bool → ℂ)
    (eval : ∀ v j k, signedEvaluation (p v) L (laurentNodes L j) k = coef v j k • V v j k)
    (net : ∀ v j k, extendTensor (V v j k) = contractSites (M v j k) (siteProduct (T v j k)))
    (χ : Ω → ExtendedTensor s d t → ℝ)
    (trivial : ∀ ω W, χ ω (extendTensor W) = φ ω W)
    (ρ : ∀ v, Ω → ((∀ i, ∀ r, E v r i) → ℂ) → ℝ)
    (σ : ∀ v, Ω → ∀ r, (((i : ExtendedSites s) → E v r i) → ℂ) → ℝ)
    (netmono : ∀ v ω (P : ∀ i, Matrix (extendedBasis s d t i) (∀ r, E v r i) ℂ) W,
      χ ω (contractSites P W) ≤ ρ v ω W)
    (mult : ∀ v ω W, ρ v ω (siteProduct W) = ∏ r, σ v ω r (W r))
    (cost : ∀ v, I v → ℝ)
    (nonneg : ∀ v ω j k r, 0 ≤ σ v ω r (T v j k r))
    (edge : ∀ v ω j k r, σ v ω r (T v j k r) ≤ exp (cost v r.2 * log 2 / a))
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) :
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    frob (Y - Z - G) ≤ tol → 
    (∀ v, (t : ℝ) * ((∑ i, cost v i) + γ / 2) ≤ w) →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro Y Z G A w herr saving size small
  refine sampleExclusion L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X p b q hb hq R frac localX tol D hD hbig htol hsmall hu ht hg
    N hL hJ haU hN hp scalar herr ?_ size small
  intro ω j k v
  rw [eval]
  refine (spectral_smul_le (coef v j k) _ (φ ω) (scalar ω)).trans ?_
  exact extendedNetworkCost _ (E v) (M v j k) (T v j k) (net v j k) (φ ω) (χ ω) (trivial ω)
    (ρ v ω) (σ v ω) (netmono v ω) (mult v ω) (cost v) a w γ ha
    (nonneg v ω j k) (edge v ω j k) (saving v)

end Q484.Spectral
