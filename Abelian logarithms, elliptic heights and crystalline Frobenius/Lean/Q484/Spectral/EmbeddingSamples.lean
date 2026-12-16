import Q484.Spectral.SampleGlobal

namespace Q484.Spectral

open Real NumberField
open scoped Classical

variable {K : Type*} [Field K] [NumberField K] {n : ℕ}

theorem embeddingSamples_card (K : Type*) [Field K] [NumberField K] (n : ℕ) :
    Fintype.card ((K →ₐ[ℚ] ℂ) × Fin n) = Module.finrank ℚ K * n := by
  rw [Fintype.card_prod, AlgHom.card, Fintype.card_fin]

theorem embeddingSamples_nonempty (K : Type*) [Field K] [NumberField K] (hn : 0 < n) :
    Nonempty ((K →ₐ[ℚ] ℂ) × Fin n) := by
  rw [← Fintype.card_pos_iff, embeddingSamples_card]
  exact Nat.mul_pos (Module.finrank_pos) hn

theorem embeddingSamples_hJ {a b N : ℕ} (hK : Module.finrank ℚ K ≤ 2^a)
    (hn : n ≤ 2^b) (hN : a+b ≤ N) :
    Fintype.card ((K →ₐ[ℚ] ℂ) × Fin n) ≤ 2^N := by
  rw [embeddingSamples_card]
  refine (Nat.mul_le_mul hK hn).trans ?_
  rw [← pow_add]
  exact Nat.pow_le_pow_right (by decide) hN

theorem embeddingSamples_sum {V : Type*} [AddCommMonoid V]
    (f : (K →ₐ[ℚ] ℂ) → Fin n → V) :
    (∑ v : (K →ₐ[ℚ] ℂ) × Fin n, f v.1 v.2) =
      ∑ i : K →ₐ[ℚ] ℂ, ∑ j : Fin n, f i j := by
  rw [Fintype.sum_prod_type]

theorem embeddingSamples_round {Ω : Type*} [Fintype Ω]
    (weights : Fin n → K) (H : (K →ₐ[ℚ] ℂ) → Fin n → EuclideanSpace ℂ Ω)
    (p : (K →ₐ[ℚ] ℂ) → Fin n → Ω → Polynomial GaussianInt)
    (F : (Ω → Polynomial GaussianInt) → EuclideanSpace ℂ Ω) (η : ℝ)
    (h : ‖(∑ v : (K →ₐ[ℚ] ℂ) × Fin n, v.1 (weights v.2) • H v.1 v.2) -
      F (fun k => ∑ i : K →ₐ[ℚ] ℂ, ∑ j, p i j k)‖ ≤ η) :
    ‖(∑ i : K →ₐ[ℚ] ℂ, ∑ j, i (weights j) • H i j) -
      F (fun k => ∑ v : (K →ₐ[ℚ] ℂ) × Fin n, p v.1 v.2 k)‖ ≤ η := by
  simpa only [Fintype.sum_prod_type] using h

theorem embeddingSamples_degree {Ω : Type*}
    (p : (K →ₐ[ℚ] ℂ) → Fin n → Ω → Polynomial GaussianInt) (L : ℕ)
    (hp : ∀ i j k, (p i j k).natDegree ≤ 2*L) :
    ∀ k, (∑ v : (K →ₐ[ℚ] ℂ) × Fin n, p v.1 v.2 k).natDegree ≤ 2*L := by
  intro k
  suffices ∀ S : Finset ((K →ₐ[ℚ] ℂ) × Fin n),
      (∑ v ∈ S, p v.1 v.2 k).natDegree ≤ 2*L from this _
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert v S hv ih =>
    rw [Finset.sum_insert hv]
    exact (Polynomial.natDegree_add_le _ _).trans (max_le (hp _ _ _) ih)

set_option maxHeartbeats 1200000 in
theorem embeddingSampleGlobal {K Ω : Type*} {n : ℕ} [Field K] [NumberField K]
    (L : ℕ) [Nonempty Ω]
    (s d t : ℕ) (hd : 0 < d) (diam a U γ : ℝ) (ha : 0 < a)
    (φ : Ω → SiteTensor s d t → ℝ)
    (ψ : Ω → (((i : ChainSites s) → ((Fin (2 * L + 1) × Bool) × ((K →ₐ[ℚ] ℂ) × Fin n)) × siteBasis s d t i) → ℂ) → ℝ)
    (unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (((Fin (2 * L + 1) × Bool) × ((K →ₐ[ℚ] ℂ) × Fin n)) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a)
    (X : ChainEntries s d t → K) (p : ((K →ₐ[ℚ] ℂ) × Fin n) → ChainEntries s d t → Polynomial GaussianInt)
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
    (N : ℕ) (hL : L ≤ 2 ^ N) (a₁ a₂ : ℕ) (hK : Module.finrank ℚ K ≤ 2^a₁) (hn : n ≤ 2^a₂) (hNsum : a₁+a₂ ≤ N) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2)
    (hp : ∀ v j, (p v j).natDegree ≤ 2*L)
    (I : ((K →ₐ[ℚ] ℂ) × Fin n) → Type) [∀ v, Fintype (I v)]
    (E : ∀ v, Fin t × I v → ExtendedSites s → Type) [∀ v r i, Fintype (E v r i)]
    (M : ∀ v, Fin (2*L+1) → Bool → ∀ i, Matrix (extendedBasis s d t i) (∀ r, E v r i) ℂ)
    (T : ∀ v, Fin (2*L+1) → Bool → ∀ r, ((i : ExtendedSites s) → E v r i) → ℂ)
    (V : ((K →ₐ[ℚ] ℂ) × Fin n) → Fin (2*L+1) → Bool → SiteTensor s d t)
    (coef : ((K →ₐ[ℚ] ℂ) × Fin n) → Fin (2*L+1) → Bool → ℂ)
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
    let _Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let _G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    let powers := fun j => gaussianSupport L (∑ v, p v j)
    let c := fun j => gaussianRealCoeff L (∑ v, p v j)
    let rounding := fun η : ℝ => η + sqrt ((∑ j, (∑ k ∈ powers j, |(c j k : ℝ)|) ^ 2) /
      (2 ^ (b + 1)) ^ 2)
    (∃ (A₀ : ChainEntries s d t → K) (weights : Fin n → K)
        (B : Fin n → ChainEntries s d t → K)
        (H : (K →ₐ[ℚ] ℂ) → Fin n → EuclideanSpace ℂ (ChainEntries s d t))
        (δ bound ε η : ℝ),
      X = (fun j => A₀ j - ∑ k, weights k * B k j) ∧
      ‖realToArray Y - ∑ i : K →ₐ[ℚ] ℂ,
        (WithLp.toLp 2 (fun j => i (A₀ j)) : EuclideanSpace ℂ (ChainEntries s d t))‖ ≤ δ ∧
      (∀ i : K →ₐ[ℚ] ℂ, ∀ j, ‖i (weights j)‖ ≤ bound) ∧
      (∀ i : K →ₐ[ℚ] ℂ, ∀ j,
        ‖(WithLp.toLp 2 (fun k => i (B j k)) : EuclideanSpace ℂ (ChainEntries s d t)) -
          H i j‖ ≤ ε) ∧
      ‖(∑ v : (K →ₐ[ℚ] ℂ) × Fin n, v.1 (weights v.2) • H v.1 v.2) -
        realToArray (fun j => ∑ k ∈ powers j, (c j k : ℝ) * (2 : ℝ) ^ k)‖ ≤ η ∧
      δ + Fintype.card (K →ₐ[ℚ] ℂ) * ((n : ℝ) * (bound * ε)) + rounding η ≤ tol) →
    (∀ v, (t : ℝ) * ((∑ i, cost v i) + γ / 2) ≤ w) →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro Y Z G A w powers c rounding casesData saving size small
  have hnpos : 0 < n := by
    by_contra! hz

    letI : IsEmpty (Fin n) := ⟨fun k => (Nat.not_lt_zero k.val) (k.isLt.trans_le hz)⟩
    obtain ⟨A₀, weights, B, H, δ, bound, ε, η, hX, hy, hweights, hB, hround, hbudget⟩ := casesData
    rw [Fintype.sum_prod_type] at hround
    have herr : frob (Y - Z - G) < 1 := by
      refine lt_of_le_of_lt ?_ htol
      change frob (Y - (fun j => dyadicTrunc (powers j) (c j) b) -
        (fun j => (Algebra.trace ℚ K (X j) : ℝ))) ≤ tol
      rw [hX]
      refine (sample_trace_to_dyadic Y A₀ Finset.univ weights B H powers c b δ bound ε η
        hy (fun i j _ => hweights i j) (fun i j _ => hB i j) hround).trans ?_
      rw [Finset.card_univ, Fintype.card_fin, add_assoc _ η]
      exact hbudget
    let i : ChainEntries s d t := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
    have hi : Y i = 1 := (identityPower_slice s d t i).mpr fun _ => ⟨rfl, rfl, rfl⟩
    have hs : ∑ j, (Y j - (Algebra.trace ℚ K (X j) : ℝ) - Z j)^2 < 1 := by
      unfold frob at herr
      rw [Real.sqrt_lt (Finset.sum_nonneg fun j _ => sq_nonneg _) (by norm_num), one_pow] at herr
      rw [sub_right_comm Y Z G] at herr
      exact herr
    apply traceRoundedNonzero Y Z X i hi q hq R frac (localX i) hs
    funext j
    simp [Z, dyadicTrunc, gaussianSupport]
  letI : Nonempty ((K →ₐ[ℚ] ℂ) × Fin n) := embeddingSamples_nonempty K hnpos
  have hJ := embeddingSamples_hJ hK hn hNsum
  have hdeg := embeddingSamples_degree (K := K) (n := n) (fun i j => p (i,j)) L
    (fun i j k => hp (i,j) k)
  refine sampleGlobal (J := (K →ₐ[ℚ] ℂ) × Fin n) L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X p b q hb hq R frac localX tol D hD hbig htol hsmall hu ht hg N hL hJ haU hN hdeg
    I E M T V coef eval net χ trivial ρ σ netmono mult cost nonneg edge scalar ?_ saving size small
  obtain ⟨A₀, weights, B, H, δ, bound, ε, η, hX, hy, hweights, hB, hround, hbudget⟩ := casesData
  refine Or.inr ⟨n, A₀, weights, B, H, δ, bound, ε, η, hX, hy, hweights, hB, ?_, hbudget⟩
  rw [Fintype.sum_prod_type] at hround
  exact hround

end Q484.Spectral

