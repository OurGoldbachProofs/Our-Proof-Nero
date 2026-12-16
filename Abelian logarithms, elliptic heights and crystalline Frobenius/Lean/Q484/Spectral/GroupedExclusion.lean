import Q484.Spectral.GroupedCost
import Q484.Spectral.TraceExclusion

namespace Q484.Spectral
open Real NumberField
open scoped Classical

noncomputable def planeValue {s d t : ℕ} {Ω : Type*}
    (φ : Ω → SiteTensor s d t → ℝ) (a : ℝ) (X : ChainEntries s d t → ℝ) : ℝ :=
  ⨆ ω, a * (log (φ ω (grouped s d t X)) / log 2)

/-- §13, from the uniform cost of individual summands to the obstruction.
The external comparison is applied only to the identity array. -/
theorem groupedExclusion {K J Ω : Type*} [Field K] [NumberField K]
    [Fintype J] [Nonempty J] [Nonempty Ω]
    (s d t : ℕ) (hd : 0 < d) (diam a U γ : ℝ) (ha : 0 < a)
    (φ : Ω → SiteTensor s d t → ℝ)
    (ψ : Ω → (((i : ChainSites s) → J × siteBasis s d t i) → ℂ) → ℝ)
    (unitφ : Ω → ((ChainSites s → Unit) → ℂ) → ℝ)
    (mono : ∀ ω (A : ∀ i, Matrix (siteBasis s d t i) (J × siteBasis s d t i) ℂ) V,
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
    (budget : 1 + a * (log 3 / log 2) + a * (log (Fintype.card J) / log 2) < U ^ 60 / 4)
    (T : J → SiteTensor s d t) :
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (support j) (c j) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    frob (Y - Z - G) ≤ tol → grouped s d t Z = ∑ j, T j →
    (∀ ω j, φ ω (T j) ≤ exp ((w - t * γ / 2) * log 2 / a)) →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro Y Z G A w herr decomp cost size small
  let i : ChainEntries s d t := fun _ => (fun _ _ => 0, fun _ => ⟨0, hd⟩)
  have hi : Y i = 1 := (identityPower_slice s d t i).mpr fun _ => ⟨rfl,rfl,rfl⟩
  have he := herr.trans_lt htol
  unfold frob at he
  rw [Real.sqrt_lt (Finset.sum_nonneg fun j _ => sq_nonneg _) (by norm_num),
    one_pow, sub_right_comm Y Z G] at he
  have hz := traceRoundedNonzero Y Z X i hi q hq R frac (localX i) he
  exact identityTraceExclusion s d t hd (planeValue φ a) diam a U γ _ atg
    X support c b q hb hq R frac localX tol D hD hbig htol hsmall hu ht hg budget
    herr (groupedCost Z hz T decomp φ ψ unitφ mono restrict unit add a
      (w - t * γ / 2) ha cost) size small

end Q484.Spectral
