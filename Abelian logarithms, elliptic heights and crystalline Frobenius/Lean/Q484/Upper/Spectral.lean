import Q484.Spectral.NetworkExclusion
import Q484.Spectral.NetworkSaving
import Q484.Tensor.Moving

namespace Q484.Upper
open Q484.Spectral
open Real NumberField
open scoped Classical

set_option maxHeartbeats 1200000 in
set_option maxRecDepth 4096 in
/-- The first alternative. A large exceptional set supplies local divisibility
and the trace approximation. The individual edge bounds and station geometry
imply the spectral saving used to exclude that alternative. -/
theorem spectral_count {K Ω G V : Type*} {I : Type} [Fintype I] [Field K] [NumberField K] [DecidableEq V]
    (emb : K →+* ℂ) (aut : G → K ≃+* K) (haut : Function.Injective aut)
    (imag : K) (himag : ∀ g, emb (aut g imag) = Complex.I)
    (place : (K →+* ℂ) → V)
    (hplace : ∀ f g, place f = place g → f = g ∨ ∀ x, f x = star (g x))
    (bad : Finset G) (degree δ : ℝ) (hdegree : 0 < degree)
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
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / log 2) * tol + D⁻¹ < 1)
    (hu : 8 ≤ U) (ht : U ^ 100 ≤ t)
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
    (x : ℕ → ℝ) (C H data : ℝ)
    (hs : (s : ℝ) ≤ U) (h0 : x 0 = 0) (hend : x s = 1 / 2)
    (hx : ∀ i < s, 0 ≤ x (i+1) ∧ 1/2 - (U ^ 3)⁻¹ ≤ x (i+1) ∧ x (i+1) ≤ 1/2)
    (hmono : ∀ i < s, x i ≤ x (i+1))
    (hdim : C + H ≤ (s : ℝ) + data + (U ^ 100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2 * H)
    (index : I ≃ Fin (s+1))
    (nonneg : ∀ ω j k r, 0 ≤ σ ω r (T j k r))
    (edge : ∀ ω j k r, σ ω r (T j k r) ≤ exp (edgeExpense s x U C H (index r.2).val * log 2 / a))
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) :
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (gaussianSupport L (p j)) (gaussianRealCoeff L (p j)) b
    let traceArray := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    (δ ≤ ∑ _v ∈ bad.image (fun g => place (emb.comp (aut g).toRingHom)), (2 : ℝ) / degree →
      (∀ j, ∀ M : Ideal (RingOfIntegers K), M.IsMaximal →
        localMultiple (2 ^ q) (R M : Set K) (X j)) ∧ frob (Y - Z - traceArray) ≤ tol) →
    (t : ℝ) * ((∑ i ∈ Finset.range s, idealStation (U ^ 20)⁻¹ (x (i+1))) + data) ≤ w →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 →
    (bad.card : ℝ) < δ * degree := by
  intro Y Z traceArray A w traceData ideal size small
  refine Q484.Tensor.moving_count emb aut haut imag himag place hplace bad degree δ hdegree ?_
  refine lt_of_not_ge fun h => ?_
  obtain ⟨localX, herr⟩ := traceData h
  have saving := networkSaving s t x U C H γ data w hu hs hg h0 hend hx hmono hdim hgap ideal
  rw [← Equiv.sum_comp index (fun i : Fin (s+1) => edgeExpense s x U C H i.val)] at saving
  exact networkExclusion (I := I) L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X p b q hb hq R frac localX tol D hD hbig htol hsmall (by linarith only [hu]) ht hg
    N hL haU hN hp E M T eval χ trivial ρ σ netmono mult
    (fun i => edgeExpense s x U C H (index i).val) nonneg edge scalar herr saving size small

end Q484.Upper
