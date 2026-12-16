import Q484.Spectral.GaussianExclusion
import Q484.Spectral.LaurentNodes
import Q484.Spectral.ExtendedNetwork

namespace Q484.Spectral
open Real NumberField
open scoped Classical

theorem networkExclusion {K Ω : Type*} {I : Type} [Fintype I] [Field K] [NumberField K]
    (L : ℕ) [Nonempty Ω]
    (s d t : ℕ) (hd : 0 < d) (diam a U γ : ℝ) (ha : 0 < a)
    (φ : Ω → SiteTensor s d t → ℝ)
    (ψ : Ω → (((i : ChainSites s) → (Fin (2 * L + 1) × Bool) × siteBasis s d t i) → ℂ) → ℝ)
    (unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) ((Fin (2 * L + 1) × Bool) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a)
    (X : ChainEntries s d t → K) (p : ChainEntries s d t → Polynomial GaussianInt)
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
    (N : ℕ) (hL : L ≤ 2 ^ N) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2)
    (hp : ∀ j, (p j).natDegree ≤ 2*L)
    (E : Fin t × I → ExtendedSites s → Type) [∀ r i, Fintype (E r i)]
    (M : Fin (2*L+1) → Bool → ∀ i, Matrix (extendedBasis s d t i) (∀ r, E r i) ℂ)
    (T : Fin (2*L+1) → Bool → ∀ r, ((i : ExtendedSites s) → E r i) → ℂ)
    (eval : ∀ j k, extendTensor (signedEvaluation p L (laurentNodes L j) k) =
      contractSites (M j k) (siteProduct (T j k)))
    (χ : Ω → ExtendedTensor s d t → ℝ)
    (trivial : ∀ ω V, χ ω (extendTensor V) = φ ω V)
    (ρ : Ω → ((∀ i, ∀ r, E r i) → ℂ) → ℝ)
    (σ : Ω → ∀ r, (((i : ExtendedSites s) → E r i) → ℂ) → ℝ)
    (netmono : ∀ ω (P : ∀ i, Matrix (extendedBasis s d t i) (∀ r, E r i) ℂ) V,
      χ ω (contractSites P V) ≤ ρ ω V)
    (mult : ∀ ω V, ρ ω (siteProduct V) = ∏ r, σ ω r (V r))
    (cost : I → ℝ)
    (nonneg : ∀ ω j k r, 0 ≤ σ ω r (T j k r))
    (edge : ∀ ω j k r, σ ω r (T j k r) ≤ exp (cost r.2 * log 2 / a))
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) :
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (gaussianSupport L (p j)) (gaussianRealCoeff L (p j)) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    frob (Y - Z - G) ≤ tol → 
    (t : ℝ) * ((∑ i, cost i) + γ / 2) ≤ w →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro Y Z G A w herr saving size small
  refine gaussianExclusion L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X p b q hb hq R frac localX tol D hD hbig htol hsmall (by linarith only [hu]) ht hg
    (gaussianNodes_budget hL ha.le hu haU hN) hp (laurentNodes L)
    (laurentNodes_injective L) (laurentNodes_ne_zero L) scalar herr ?_ size small
  intro ω j k
  exact extendedNetworkCost _ E (M j k) (T j k) (eval j k) (φ ω) (χ ω) (trivial ω)
    (ρ ω) (σ ω) (netmono ω) (mult ω) cost a w γ ha (nonneg ω j k) (edge ω j k) saving

end Q484.Spectral
