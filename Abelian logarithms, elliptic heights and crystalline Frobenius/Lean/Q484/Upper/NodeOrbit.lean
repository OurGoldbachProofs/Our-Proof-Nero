import Q484.Upper.NodeFirst
import Q484.Upper.SignedSum
import Q484.Upper.FactorData
import Q484.Upper.PowerModels
import Q484.Upper.Actual
import Q484.Quant.Galois

namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Real NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem nodeOrbitUpper.strict {K F Ω J : Type} [Fintype J] [Nonempty J] [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (threshold : ℝ)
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
    (p : K → J → ChainEntries s d t → Polynomial GaussianInt)
    (b q : ℕ) (hb : 0 < (b : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y)
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / log 2) * tol + D⁻¹ < 1)
    (hu : 8 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (N : ℕ) (hL : L ≤ 2 ^ N) (hJ : Fintype.card J ≤ 2 ^ N) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2)
    (hp : ∀ ξ j, (∑ v, p ξ v j).natDegree ≤ 2*L)
    (x : ℕ → ℝ) (C H data : ℝ)
    (hs : (s : ℝ) ≤ U) (h0 : x 0 = 0) (hend : x s = 1 / 2)
    (hx : ∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2)
    (hmono : ∀ i < s, x i ≤ x (i+1))
    (hdim : C + H ≤ (s : ℝ) + data + (U ^ 100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2 * H)
    (nodes : ∀ ξ v ω j k, φ ω (signedEvaluation (p ξ v) L (laurentNodes L j) k) ≤
      exp (((t : ℝ) * (∑ i : Fin (s+1), edgeExpense s x U C H i.val)) * log 2 / a))
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) 
    (cover : CenteredDiscCover K)
    (base : ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)) → K) (hbase : ∃ j, base j ≠ 0)
    (hR : ∀ m : Ideal (𝓞 K), ∀ y : 𝓞 K, algebraMap (𝓞 K) K y ∈ R m)
    (model : (K ≃ₐ[F] K) → Entry s d → ℂ)
    (P ε B V roundErr : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    let f := orbitEmbedding (F := F) τ
    let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)
    let X := powerArray base t
    let δ := (t : ℝ) * V ^ (t-1) * ε
    let err := (t : ℝ) * B ^ (t-1) * (2 : ℝ) ^ (-P)
    let Y := identityPower s d t
    let Z := fun ξ j => dyadicTrunc (gaussianSupport L (∑ v, p ξ v j)) (gaussianRealCoeff L (∑ v, p ξ v j)) b
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    logb 2 (Module.finrank ℚ K : ℝ) + logb 2 |(NumberField.discr K : ℝ)| /
      (Module.finrank ℚ K : ℝ) + q + t * (logb 2 (FractionalIdeal.absNorm (shiftFraction 0 base hbase) : ℝ) /
        (Module.finrank ℚ K : ℝ)) + q ≤ threshold * 2 * (P / 3) →
    (∀ g : K ≃ₐ[F] K, g ≠ 1 → FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r) →
        arrayNorm ((fun j => f g (base j)) - model g) ≤ (2 : ℝ) ^ (-P)) →
    (∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ B) →
    arrayNorm (fun j => τ (base j)) ≤ V → arrayNorm (identityEntry s d) ≤ V →
    arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤ ε →
    (∀ ξ ∈ shiftIdeal q X, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (P / 3)) →
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
        t (fun j => ∑ v, p ξ v j) L b (P / 3) roundErr)) →
    δ + (Module.finrank ℚ K : ℝ) *
      ((2 : ℝ) ^ (-(q : ℝ)) * B ^ t + (2 : ℝ) ^ (P / 3) * err) + roundErr ≤ tol →
    (t : ℝ) * ((∑ j ∈ Finset.range s, idealStation (U ^ 20)⁻¹ (x (j+1))) + data) ≤ w →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 →
    (bad.card : ℝ) < threshold * (Module.finrank ℚ K : ℝ) ∧
    (bad.card : ℝ) / (univ : Finset (K ≃ₐ[F] K)).card < (Module.finrank ℚ F : ℝ) * threshold := by
  intro f bad X δ err Y Z A w budget rect sizeX hτ hI hε rounding loss ideal size small
  have hf : Function.Injective f := orbitEmbedding_injective τ
  have hfi : ∀ g, f g (algebraMap F K i) = Complex.I := orbitEmbedding_i τ i hi
  have htest (g) (h : g ∈ bad) :=
    actual_event_budget e pool haux hdv eqns comp hc act r z y hr hy hpool g (mem_filter.mp h).2
  have he : 1 ∉ bad := fun h => (htest 1 h).1 rfl
  obtain ⟨models, hm, hm', hin, hout⟩ := pairedPowerModels f hf _ hfi bad base model t B P hP sizeX
    (fun g hg => rect g (htest g hg).1 (htest g hg).2)
  have realErr := realPower_error base t τ hτ hI hε
  have herr : 0 ≤ err := by unfold err; positivity
  have hX : ∃ j, X j ≠ 0 := by
    obtain ⟨j,hj⟩ := hbase
    exact ⟨fun _ => j, Finset.prod_ne_zero_iff.mpr (fun _ _ => hj)⟩
  have hcount := nodeAlternative f hf _ hfi bad 1 he threshold L s d t hd diam a U γ ha
    φ ψ unitφ mono restrict unit add atg X p b q hb hq R frac tol D hD hbig htol hsmall hu ht hg
    N hL hJ haU hN hp x C H data hs h0 hend hx hmono hdim hgap
    nodes scalar cover base (fun j k => j k) (fun _ => rfl) hbase hX hR models
    P δ (B ^ t) err roundErr hP (pow_nonneg hB t) herr budget hin hout realErr
    (fun ξ hξ hbξ => by
      rw [paired_expansion f hf _ hfi bad (fun g => powerVector (model g) t) models hm hm'
        (fun v hv => (hout v hv).1) ξ]
      have hξg : ∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (P / 3) :=
        fun g hg => hbξ _ (mem_union.mpr (Or.inl (mem_image_of_mem _ hg)))
      obtain ⟨factors⟩ := rounding ξ hξ hξg
      rw [← signedSum]
      exact factors.bound (signedWeights_bound f bad ξ _ hξg)
        (signedSum_real f hf _ hfi bad model t ξ models hm hm' (fun v hv => (hout v hv).1)))
    loss ideal size small
  refine ⟨hcount, ?_⟩
  rw [card_univ, div_lt_iff₀ (by positivity : 0 < (Fintype.card (K ≃ₐ[F] K) : ℝ))]
  refine lt_of_lt_of_eq hcount ?_
  rw [orbit_degree F K]
  ring

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem nodeOrbitUpper {K F Ω J : Type} [Fintype J] [Nonempty J] [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    (τ : K →ₐ[ℚ] ℂ) (i : F) (hi : τ (algebraMap F K i) = Complex.I)
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (threshold : ℝ)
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
    (p : K → J → ChainEntries s d t → Polynomial GaussianInt)
    (b q : ℕ) (hb : 0 < (b : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y)
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / log 2) * tol + D⁻¹ < 1)
    (hu : 8 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (N : ℕ) (hL : L ≤ 2 ^ N) (hJ : Fintype.card J ≤ 2 ^ N) (haU : a ≤ U ^ 2) (hN : (N : ℝ) ≤ U ^ 2)
    (hp : ∀ ξ j, (∑ v, p ξ v j).natDegree ≤ 2*L)
    (x : ℕ → ℝ) (C H data : ℝ)
    (hs : (s : ℝ) ≤ U) (h0 : x 0 = 0) (hend : x s = 1 / 2)
    (hx : ∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2)
    (hmono : ∀ i < s, x i ≤ x (i+1))
    (hdim : C + H ≤ (s : ℝ) + data + (U ^ 100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2 * H)
    (nodes : ∀ ξ v ω j k, φ ω (signedEvaluation (p ξ v) L (laurentNodes L j) k) ≤
      exp (((t : ℝ) * (∑ i : Fin (s+1), edgeExpense s x U C H i.val)) * log 2 / a))
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) 
    (cover : CenteredDiscCover K)
    (base : ((Fin 3 → Fin s → Fin 2) × (Fin 2 → Fin d)) → K) (hbase : ∃ j, base j ≠ 0)
    (hR : ∀ m : Ideal (𝓞 K), ∀ y : 𝓞 K, algebraMap (𝓞 K) K y ∈ R m)
    (model : (K ≃ₐ[F] K) → Entry s d → ℂ)
    (P ε B V roundErr : ℝ) (hP : 0 ≤ P) (hB : 0 ≤ B) :
    let f := orbitEmbedding (F := F) τ
    let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)
    let X := powerArray base t
    let δ := (t : ℝ) * V ^ (t-1) * ε
    let err := (t : ℝ) * B ^ (t-1) * (2 : ℝ) ^ (-P)
    let Y := identityPower s d t
    let Z := fun ξ j => dyadicTrunc (gaussianSupport L (∑ v, p ξ v j)) (gaussianRealCoeff L (∑ v, p ξ v j)) b
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    logb 2 (Module.finrank ℚ K : ℝ) + logb 2 |(NumberField.discr K : ℝ)| /
      (Module.finrank ℚ K : ℝ) + q + t * (logb 2 (FractionalIdeal.absNorm (shiftFraction 0 base hbase) : ℝ) /
        (Module.finrank ℚ K : ℝ)) + q ≤ threshold * 2 * (P / 3) →
    (∀ g : K ≃ₐ[F] K, g ≠ 1 → FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r) →
        arrayNorm ((fun j => f g (base j)) - model g) ≤ (2 : ℝ) ^ (-P)) →
    (∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ B) →
    arrayNorm (fun j => τ (base j)) ≤ V → arrayNorm (identityEntry s d) ≤ V →
    arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤ ε →
    (∀ ξ ∈ shiftIdeal q X, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (P / 3)) →
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
        t (fun j => ∑ v, p ξ v j) L b (P / 3) roundErr)) →
    δ + (Module.finrank ℚ K : ℝ) *
      ((2 : ℝ) ^ (-(q : ℝ)) * B ^ t + (2 : ℝ) ^ (P / 3) * err) + roundErr ≤ tol →
    (t : ℝ) * ((∑ j ∈ Finset.range s, idealStation (U ^ 20)⁻¹ (x (j+1))) + data) ≤ w →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 →
    (bad.card : ℝ) / (univ : Finset (K ≃ₐ[F] K)).card ≤ (Module.finrank ℚ F : ℝ) * threshold := by
  intro f bad X δ err Y Z A w budget rect sizeX hτ hI hε rounding loss ideal size small
  exact (nodeOrbitUpper.strict τ i hi e pool haux hdv eqns comp hc act r y z hr hy hpool
    threshold L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg p b q hb hq
    R frac tol D hD hbig htol hsmall hu ht hg N hL hJ haU hN hp x C H data hs h0 hend hx
    hmono hdim hgap nodes scalar cover base hbase hR model P ε B V roundErr hP hB
    budget rect sizeX hτ hI hε rounding loss ideal size small).2.le

end Q484.Upper






