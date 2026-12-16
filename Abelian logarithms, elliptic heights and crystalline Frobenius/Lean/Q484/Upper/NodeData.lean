import Q484.Upper.AssignedData
import Q484.Upper.NodeOrbit
import Q484.Upper.ChainData
import Q484.Upper.Ideal
import Q484.Upper.GridCost

namespace Q484.Upper
open Q484.Main Q484.Stopping Q484.Quant Q484.Spectral Q484.Readout Q484.Criterion
open Real NumberField Finset
open scoped NumberField Classical

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

structure NodeOrbitData {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (threshold : ℝ) where
  Ω : Type
  J : Type
  [instJ : Fintype J]
  [neJ : Nonempty J]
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
  ψ : Ω → (((i : ChainSites s) → ((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) → ℂ) → ℝ
  unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ
  mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (((Fin (2 * L + 1) × Bool) × J) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V
  restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V
  unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1
  add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j)
  atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a
  p : K → J → ChainEntries s d t → Polynomial GaussianInt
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
  hJ : Fintype.card J ≤ 2 ^ N
  haU : a ≤ U ^ 2
  hN : (N : ℝ) ≤ U ^ 2
  hp : ∀ ξ j, (∑ v, p ξ v j).natDegree ≤ 2*L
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
  hcost₀ : 0 ≤ (t : ℝ) * (∑ i : Fin (s+1), edgeExpense s x U C H i.val)
  assigned : ∀ ξ v ω, Nonempty (AssignedData (φ ω) a (edgeExpense s x U C H) (p ξ v)) ∨ (p ξ v = 0 ∧ φ ω 0 = 0)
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
    let bad := univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)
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
    (∀ g : K ≃ₐ[F] K, g ≠ 1 → FrequencyBudget
      ((samplingSubgroup e pool haux hdv (fun l => pulledGraph (hc l) (z l))).map
        (act g).toAddEquiv.toAddMonoidHom)
      ((integralSolutions eqns).toAddSubgroup.map (reduceIntegral modulus)) (y ^ r) →
        Nonempty (ChainData τ g base (model g) P)) ∧
    (∀ v : K →ₐ[ℚ] ℂ, arrayNorm (fun j => v (base j)) + 1 ≤ B) ∧
    arrayNorm (fun j => τ (base j)) ≤ V ∧ arrayNorm (identityEntry s d) ≤ V ∧
    arrayNorm ((fun j => τ (base j)) - identityEntry s d) ≤ ε ∧
    (∀ ξ ∈ shiftIdeal q X, (∀ g ∈ bad, ‖f g ξ‖ ≤ (2 : ℝ) ^ (P / 3)) →
      Nonempty (RoundedFactors (signedArrays model bad) (signedWeights f bad ξ)
        t (fun j => ∑ v, p ξ v j) L b (P / 3) roundErr)) ∧
    δ + (Module.finrank ℚ K : ℝ) *
      ((2 : ℝ) ^ (-(q : ℝ)) * B ^ t + (2 : ℝ) ^ (P / 3) * err) + roundErr ≤ tol ∧
    (data = log d / log 2 ∧ Nonempty (IdealEdges φ a U x)) ∧
    0 ≤ w + A ∧ ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1

theorem NodeOrbitData.strict {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (threshold : ℝ)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (cert : NodeOrbitData e pool haux hdv eqns comp hc act r y z threshold) :
    ((univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)).card : ℝ) <
      threshold * (Module.finrank ℚ K : ℝ) ∧
    ((univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)).card : ℝ) /
        (univ : Finset (K ≃ₐ[F] K)).card < (Module.finrank ℚ F : ℝ) * threshold := by
  obtain @⟨Ω, J, instJ, neJ, instΩ, τ, i, hi, L, s, d, t, hd, diam, a, U, γ, ha, φ, ψ, unitφ, mono, restrict, unit, add, atg, p, b, q, hb, hq, R, frac, tol, D, hD, hbig, htol, hsmall, hu, ht, hg, N, hL, hJ, haU, hN, hp, x, C, H, data, hs, h0, hend, hx, hmono, hdim, hgap, hcost₀, assigned, scalar, cover, base, hbase, hR, model, P, ε, B, V, roundErr, hP, hB, bounds⟩ := cert
  obtain ⟨budget, rect, sizeX, hτ, hI, hε, rounding, loss, ideal, size, small⟩ := bounds
  obtain ⟨G, hG, clears, hcost⟩ := budget
  exact nodeOrbitUpper.strict τ i hi e pool haux hdv eqns comp hc act r y z hr hy hpool threshold
    L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg p b q hb hq R frac tol D hD hbig htol hsmall hu ht hg N hL hJ haU hN hp x C H data hs h0 hend hx hmono hdim hgap (by
      intro ξ v ω j k
      rcases assigned ξ v ω with cert | ⟨hp0,hφ0⟩
      · exact (Classical.choice cert).bound ha hcost₀ L j k
      · rw [hp0, show signedEvaluation (s:=s) (d:=d) (t:=t) 0 L (laurentNodes L j) k = 0 by
          funext y
          simp [signedEvaluation,gaussianEval], hφ0]
        exact (Real.exp_pos _).le) scalar cover base hbase hR model P ε B V roundErr hP hB
    (grid_cost base hbase G hG clears q t hcost)
    (fun g hg' hf => (Classical.choice (rect g hg' hf)).bound)
    sizeX hτ hI hε rounding loss (by
      rw [ideal.1]
      exact (Classical.choice ideal.2).bound ha) size small

theorem NodeOrbitData.upper {K F : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra F K] [IsScalarTower ℚ F K]
    [FiniteDimensional F K] [IsGalois F K] [Fintype (K ≃ₐ[F] K)]
    {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ) (pool : Finset ℕ)
    [∀ l : ↥pool, Fact l.val.Prime] {modulus aux : ℕ} [NeZero modulus]
    (haux : aux ∣ modulus) (hdv : ∀ l : ↥pool, l.val ∣ modulus)
    (eqns : Set (κ → ℤ))
    (comp : ∀ l : ↥pool, Submodule (ZMod l.val) (κ → ZMod l.val))
    (hc : ∀ l : ↥pool, IsCompl (reducedEquationLattice l.val eqns) (comp l))
    (act : (K ≃ₐ[F] K) →* CoordinateAut κ modulus) (r y : ℕ)
    (z : ∀ l : ↥pool, comp l →ₗ[ZMod l.val] reducedEquationLattice l.val eqns)
    (threshold : ℝ)
    (hr : 0 < r) (hy : 0 < y) (hpool : ∀ l ∈ pool, y ≤ l)
    (cert : NodeOrbitData e pool haux hdv eqns comp hc act r y z threshold) :
    ((univ.filter (fun g : K ≃ₐ[F] K => complementEvent
      (fun l : ↥pool => reducedEquationLattice l.val eqns) comp hc
      (fun l => reduceRepresentation (hdv l) act) r g z)).card : ℝ) /
        (univ : Finset (K ≃ₐ[F] K)).card ≤ (Module.finrank ℚ F : ℝ) * threshold := by
  exact (NodeOrbitData.strict e pool haux hdv eqns comp hc act r y z threshold hr hy hpool cert).2.le

end Q484.Upper






