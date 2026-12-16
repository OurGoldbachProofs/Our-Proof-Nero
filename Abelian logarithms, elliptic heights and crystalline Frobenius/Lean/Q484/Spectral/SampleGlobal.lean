import Q484.Spectral.SampleNetworkExclusion
import Q484.Spectral.PowerTraceRound

namespace Q484.Spectral
open Real NumberField
open scoped Classical

/-- Both trace constructions feed the same network exclusion after rounding. -/
theorem sampleGlobal {K Ω J : Type*} [Fintype J] [Nonempty J] [Field K] [NumberField K]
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

    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    let powers := fun j => gaussianSupport L (∑ v, p v j)
    let c := fun j => gaussianRealCoeff L (∑ v, p v j)
    let rounding := fun η : ℝ => η + sqrt ((∑ j, (∑ k ∈ powers j, |(c j k : ℝ)|) ^ 2) /
      (2 ^ (b + 1)) ^ 2)
    ((∃ (u v : K →ₐ[ℚ] ℂ) (B : ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)) → K)
        (H : (K →ₐ[ℚ] ℂ) → ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)) → ℂ)
        (ξ : K) (S : Finset (K →ₐ[ℚ] ℂ)) (δ r Rmax bound ε η : ℝ),
      X = (fun j => ξ * ∏ k, B (j k)) ∧
      0 ≤ r ∧ 0 ≤ Rmax ∧ 0 ≤ bound ∧ 0 ≤ ε ∧
      ‖realToArray Y - (1/2 : ℂ) •
        (tracePower (u ∘ B) t + tracePower (v ∘ B) t)‖ ≤ δ ∧
      (∀ i ∉ S, ‖i ξ - ((if i = u then (1/2 : ℂ) else 0) +
        (if i = v then (1/2 : ℂ) else 0))‖ ≤ r) ∧
      (∀ i : K →ₐ[ℚ] ℂ, arrayNorm (i ∘ B) ≤ bound) ∧
      u ∉ S ∧ v ∉ S ∧ (∀ i ∈ S, ‖i ξ‖ ≤ Rmax) ∧
      (∀ i ∈ S, arrayNorm (H i) ≤ bound) ∧
      (∀ i ∈ S, arrayNorm ((i ∘ B) - H i) ≤ ε) ∧
      ‖(-(∑ i ∈ S, i ξ • tracePower (H i) t)) -
        realToArray (fun j => ∑ k ∈ powers j, (c j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η ∧
      δ + (Fintype.card (K →ₐ[ℚ] ℂ) : ℝ) *
        (r * bound ^ t + Rmax * ((t : ℝ) * bound ^ (t-1) * ε)) + rounding η ≤ tol)
    ∨ (∃ (n : ℕ) (A₀ : ChainEntries s d t → K) (liftCoeff : Fin n → K)
        (B : Fin n → ChainEntries s d t → K)
        (H : (K →ₐ[ℚ] ℂ) → Fin n → EuclideanSpace ℂ (ChainEntries s d t))
        (δ bound ε η : ℝ),
      X = (fun j => A₀ j - ∑ k, liftCoeff k * B k j) ∧
      ‖realToArray Y - ∑ i : K →ₐ[ℚ] ℂ,
        (WithLp.toLp 2 (fun j => i (A₀ j)) : EuclideanSpace ℂ (ChainEntries s d t))‖ ≤ δ ∧
      (∀ i : K →ₐ[ℚ] ℂ, ∀ j, ‖i (liftCoeff j)‖ ≤ bound) ∧
      (∀ i : K →ₐ[ℚ] ℂ, ∀ j,
        ‖(WithLp.toLp 2 (fun k => i (B j k)) : EuclideanSpace ℂ (ChainEntries s d t)) -
          H i j‖ ≤ ε) ∧
      ‖(∑ i : K →ₐ[ℚ] ℂ, ∑ j, i (liftCoeff j) • H i j) -
        realToArray (fun j => ∑ k ∈ powers j, (c j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η ∧
      δ + Fintype.card (K →ₐ[ℚ] ℂ) * ((n : ℝ) * (bound * ε)) + rounding η ≤ tol)) →
    (∀ v, (t : ℝ) * ((∑ i, cost v i) + γ / 2) ≤ w) →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro Y Z A w powers c rounding casesData saving size small
  refine sampleNetworkExclusion L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X p b q hb hq R frac localX tol D hD hbig htol hsmall hu ht hg N hL hJ haU hN hp
    I E M T V coef eval net χ trivial ρ σ netmono mult cost nonneg edge scalar ?_ saving size small
  change frob (Y - Z - (fun j => (Algebra.trace ℚ K (X j) : ℝ))) ≤ tol
  rcases casesData with h | h
  · obtain ⟨u,v,B,H,ξ,S,δ,r,Rmax,bound,ε,η,hX,hr,hR,hm,he,hy,hs,hB,hu',hv,hξ,hH,herr,hround,hbudget⟩ := h
    rw [hX]
    refine (power_trace_to_dyadic u v B H ξ t S Y powers c b δ r Rmax bound ε η
      hr hR hm he hy hs hB hu' hv hξ hH herr hround).trans ?_
    rw [add_assoc _ η]
    exact hbudget
  · obtain ⟨n,A₀,liftCoeff,B,H,δ,bound,ε,η,hX,hy,hlift,hB,hround,hbudget⟩ := h
    rw [hX]
    refine (sample_trace_to_dyadic Y A₀ Finset.univ liftCoeff B H powers c b δ bound ε η
      hy (fun i j _ => hlift i j) (fun i j _ => hB i j) hround).trans ?_
    rw [Finset.card_univ, Fintype.card_fin, add_assoc _ η]
    exact hbudget

end Q484.Spectral

