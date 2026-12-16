import Q484.Upper.Orbit
import Q484.Upper.ChainData
import Q484.Upper.Ideal
import Q484.Upper.GridCost

namespace Q484.MovingCompare
open Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Real NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure MovingData {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    (event : (K ≃ₐ[F] K) → Prop) (threshold : ℝ) where
  Ω : Type
  J : Type
  [instJ : Fintype J]
  [instΩ : Nonempty Ω]
  τ : K →ₐ[ℚ] ℂ
  i : F
  hi : τ (algebraMap F K i) = Complex.I
  L : ℕ
  s : ℕ
  d : ℕ
  t : ℕ
  hd : 0 < d
  diam : ℝ
  a : ℝ
  U : ℝ
  γ : ℝ
  ha : 0 < a
  φ : Ω → SiteTensor s d t → ℝ
  ψ : Ω → (((i : ChainSites s) → (Fin (2 * L + 1) × Bool) × siteBasis s d t i) → ℂ) → ℝ
  unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ
  mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) ((Fin (2 * L + 1) × Bool) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V
  restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V
  unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1
  add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j)
  atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a
  p : K → ChainEntries s d t → Polynomial GaussianInt
  b : ℕ
  q : ℕ
  hb : 0 < (b : ℝ)
  hq : 0 < q
  R : Ideal (RingOfIntegers K) → Subring K
  frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y
  tol : ℝ
  D : ℝ
  hD : 0 < D
  hbig : (b : ℝ) * D ≤ q
  htol : tol < 1
  hsmall : (3 / log 2) * tol + D⁻¹ < 1
  hu : 8 ≤ U
  ht : U ^ 100 ≤ t
  hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2
  N : ℕ
  hL : L ≤ 2 ^ N
  haU : a ≤ U ^ 2
  hN : (N : ℝ) ≤ U ^ 2
  hp : ∀ ξ j, (p ξ j).natDegree ≤ 2*L
  E : Fin t × J → ExtendedSites s → Type
  [instE : ∀ r i, Fintype (E r i)]
  M : K → Fin (2*L+1) → Bool → ∀ i, Matrix (extendedBasis s d t i) (∀ r, E r i) ℂ
  T : K → Fin (2*L+1) → Bool → ∀ r, ((i : ExtendedSites s) → E r i) → ℂ
  eval : ∀ ξ j k, extendTensor (signedEvaluation (p ξ) L (laurentNodes L j) k) =
      contractSites (M ξ j k) (siteProduct (T ξ j k))
  χ : Ω → ExtendedTensor s d t → ℝ
  trivial : ∀ ω V, χ ω (extendTensor V) = φ ω V
  ρ : Ω → ((∀ i, ∀ r, E r i) → ℂ) → ℝ
  σ : Ω → ∀ r, (((i : ExtendedSites s) → E r i) → ℂ) → ℝ
  netmono : ∀ ω (P : ∀ i, Matrix (extendedBasis s d t i) (∀ r, E r i) ℂ) V,
      χ ω (contractSites P V) ≤ ρ ω V
  mult : ∀ ω V, ρ ω (siteProduct V) = ∏ r, σ ω r (V r)
  x : ℕ → ℝ
  C : ℝ
  H : ℝ
  data : ℝ
  hs : (s : ℝ) ≤ U
  h0 : x 0 = 0
  hend : x s = 1 / 2
  hx : ∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2
  hmono : ∀ i < s, x i ≤ x (i+1)
  hdim : C + H ≤ (s : ℝ) + data + (U ^ 100)⁻¹
  hgap : 1 ≤ (s : ℝ) - 2 * H
  index : EdgeAllocation J s x U C H
  nonneg : ∀ ξ ω j k r, 0 ≤ σ ω r (T ξ j k r)
  edge : ∀ ξ ω j k r, σ ω r (T ξ j k r) ≤ exp (index.val r.2 * log 2 / a)
  scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V
  cover : CenteredDiscCover K
  base : ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)) → K
  hbase : ∃ j, base j ≠ 0
  hR : ∀ m : Ideal (𝓞 K), ∀ y : 𝓞 K, algebraMap (𝓞 K) K y ∈ R m
  model : (K ≃ₐ[F] K) → Entry s d → ℂ
  P : ℝ
  ε : ℝ
  B : ℝ
  V : ℝ
  roundErr : ℝ
  hP : 0 ≤ P
  hB : 0 ≤ B
  bounds :
    let f := orbitEmbedding (F := F) τ
    let bad := univ.filter (fun g : K ≃ₐ[F] K => g ≠ 1 ∧ event g)
    let X := powerArray base t
    let δ := (t : ℝ) * V ^ (t-1) * ε
    let err := (t : ℝ) * B ^ (t-1) * (2 : ℝ) ^ (-P)
    let Y := identityPower s d t
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    (∃ G : Ideal (𝓞 K), G ≠ ⊥ ∧ (∀ j, Q484.Smooth.IdealClears G (base j)) ∧
      logb 2 (Module.finrank ℚ K : ℝ) + logb 2 |(NumberField.discr K : ℝ)| /
        (Module.finrank ℚ K : ℝ) + q + t * (Q484.Smooth.normalizedLogNorm G / log 2) +
          q ≤ threshold * 2 * (P / 3)) ∧
    (∀ g : K ≃ₐ[F] K, g ≠ 1 → event g →
        Nonempty (ChainData τ g base (model g) P)) ∧
    (∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ B) ∧
    arrayNorm (fun j => τ (base j)) ≤ V ∧ arrayNorm (identityEntry s d) ≤ V ∧
    arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤ ε ∧
    (∀ ξ ∈ shiftIdeal q X, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (P / 3)) →
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
        t (p ξ) L b (P / 3) roundErr)) ∧
    δ + (Module.finrank ℚ K : ℝ) *
      ((2 : ℝ) ^ (-(q : ℝ)) * B ^ t + (2 : ℝ) ^ (P / 3) * err) + roundErr ≤ tol ∧
    (data = log d / log 2 ∧ Nonempty (IdealEdges φ a U x)) ∧
    0 ≤ w + A ∧ ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1

theorem MovingData.upper {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    (event : (K ≃ₐ[F] K) → Prop) (threshold : ℝ)
    (cert : MovingData event threshold) :
    ((univ.filter (fun g : K ≃ₐ[F] K => g ≠ 1 ∧ event g)).card : ℝ) <
      threshold * (Module.finrank ℚ K : ℝ) := by
  obtain @⟨Ω, J, instJ, instΩ, τ, i, hi, L, s, d, t, hd, diam, a, U, γ, ha, φ, ψ, unitφ, mono, restrict, unit, add, atg, p, b, q, hb, hq, R, frac, tol, D, hD, hbig, htol, hsmall, hu, ht, hg, N, hL, haU, hN, hp, E, instE, M, T, eval, χ, trivial, ρ, σ, netmono, mult, x, C, H, data, hs, h0, hend, hx, hmono, hdim, hgap, index, nonneg, edge, scalar, cover, base, hbase, hR, model, P, ε, B, V, roundErr, hP, hB, bounds⟩ := cert
  obtain ⟨budget, rect, sizeX, hτ, hI, hε, rounding, loss, ideal, size, small⟩ := bounds
  obtain ⟨G, hG, clears, hcost⟩ := budget
  let f := orbitEmbedding (F := F) τ
  let bad := univ.filter (fun g : K ≃ₐ[F] K => g ≠ 1 ∧ event g)
  let X := powerArray base t
  let δ := (t : ℝ) * V ^ (t-1) * ε
  let err := (t : ℝ) * B ^ (t-1) * (2 : ℝ) ^ (-P)
  have hf : Function.Injective f := orbitEmbedding_injective τ
  have hfi : ∀ g, f g (algebraMap F K i) = Complex.I := orbitEmbedding_i τ i hi
  have htest (g) (h : g ∈ bad) :=
    (mem_filter.mp h).2
  have he : 1 ∉ bad := fun h => (htest 1 h).1 rfl
  obtain ⟨models, hm, hm', hin, hout⟩ := pairedPowerModels f hf _ hfi bad base model t B P hP sizeX
    (fun g hg => (Classical.choice (rect g (htest g hg).1 (htest g hg).2)).bound)
  have realErr := realPower_error base t τ hτ hI hε
  have herr : 0 ≤ err := by unfold err; positivity
  have hX : ∃ j, X j ≠ 0 := by
    obtain ⟨j,hj⟩ := hbase
    exact ⟨fun _ => j, Finset.prod_ne_zero_iff.mpr (fun _ _ => hj)⟩
  have hcount := firstAlternative f hf _ hfi bad 1 he threshold L s d t hd diam a U γ ha
    φ ψ unitφ mono restrict unit add atg X p b q hb hq R frac tol D hD hbig htol hsmall hu ht hg
    N hL haU hN hp E M T eval χ trivial ρ σ netmono mult x C H data hs h0 hend hx hmono hdim hgap
    index nonneg edge scalar cover base (fun j k => j k) (fun _ => rfl) hbase hX hR models
    P δ (B ^ t) err roundErr hP (pow_nonneg hB t) herr (grid_cost base hbase G hG clears q t hcost) hin hout realErr
    (fun ξ hξ hbξ => by
      rw [paired_expansion f hf _ hfi bad (fun g => powerVector (model g) t) models hm hm'
        (fun v hv => (hout v hv).1) ξ]
      have hξg : ∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (P / 3) :=
        fun g hg => hbξ _ (mem_union.mpr (Or.inl (mem_image_of_mem _ hg)))
      obtain ⟨factors⟩ := rounding ξ hξ hξg
      rw [← signedSum]
      exact factors.bound (signedWeights_bound f bad ξ _ hξg)
        (signedSum_real f hf _ hfi bad model t ξ models hm hm' (fun v hv => (hout v hv).1)))
    loss (by rw [ideal.1]; exact (Classical.choice ideal.2).bound ha) size small
  exact hcount

end Q484.MovingCompare



