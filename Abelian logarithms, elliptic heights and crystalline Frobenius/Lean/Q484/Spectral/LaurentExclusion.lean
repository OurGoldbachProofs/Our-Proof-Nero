import Q484.Spectral.GroupedLaurent
import Q484.Spectral.GroupedExclusion

namespace Q484.Spectral
open Real NumberField
open scoped Classical

theorem laurentExclusion {K Ω : Type*} [Field K] [NumberField K]
    (L : ℕ) [Nonempty Ω]
    (s d t : ℕ) (hd : 0 < d) (diam a U γ : ℝ) (ha : 0 < a)
    (φ : Ω → SiteTensor s d t → ℝ)
    (ψ : Ω → (((i : ChainSites s) → Fin (2 * L + 1) × siteBasis s d t i) → ℂ) → ℝ)
    (unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (Fin (2 * L + 1) × siteBasis s d t i) ℂ) V,
      φ ω (contractSites A V) ≤ ψ ω V)
    (restrict : ∀ ω (A : ∀ i, Matrix Unit (siteBasis s d t i) ℂ) V,
      unitφ ω (contractSites A V) ≤ φ ω V)
    (unit : ∀ ω (c : ℂ), c ≠ 0 → unitφ ω (fun _ => c) = 1)
    (add : ∀ ω V, ψ ω (blockTensor V) = ∑ j, φ ω (V j))
    (atg : twoErrorAt (identityPower s d t) (planeValue φ a) diam a)
    (X : ChainEntries s d t → K) (support : ChainEntries s d t → Finset ℤ)
    (c : ChainEntries s d t → ℤ → ℤ)
    (b q : ℕ) (hb : 0 < (b : ℝ)) (hq : 0 < q)
    (R : Ideal (RingOfIntegers K) → Subring K)
    (frac : ∀ M : Ideal (RingOfIntegers K), M.IsMaximal → ∀ r ∈ R M,
      ∃ u : RingOfIntegers K, u ∉ M ∧ ∃ y : RingOfIntegers K,
        algebraMap (RingOfIntegers K) K u * r = algebraMap (RingOfIntegers K) K y)
    (localX : ∀ j, ∀ M : Ideal (RingOfIntegers K), M.IsMaximal →
      localMultiple (2 ^ q) (R M : Set K) (X j))
    (tol D : ℝ) (hD : 0 < D) (hbig : (b : ℝ) * D ≤ q)
    (htol : tol < 1) (hsmall : (3 / log 2) * tol + D⁻¹ < 1)
    (hu : 1 ≤ U) (ht : U ^ 100 ≤ t)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (budget : 1 + a * (log 3 / log 2) + a * (log (Fintype.card (Fin (2 * L + 1))) / log 2) < U ^ 60 / 4)
    (hs : ∀ j, ∀ i ∈ support j, -(L : ℤ) ≤ i ∧ i ≤ L)
    (x : Fin (2 * L + 1) → ℂ) (hx : Function.Injective x) (hn : ∀ j, x j ≠ 0)
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) :
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (support j) (c j) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    frob (Y - Z - G) ≤ tol → 
    (∀ ω j, φ ω (siteEvaluation support c (x j)) ≤ exp ((w - t * γ / 2) * log 2 / a)) →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro Y Z G A w herr cost size small
  obtain ⟨T, decomp, bound⟩ := groupedLaurent support c L b hs x hx hn φ scalar _ cost
  exact groupedExclusion s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X support c b q hb hq R frac localX tol D hD hbig htol hsmall hu ht hg budget
    T herr decomp bound size small

end Q484.Spectral
