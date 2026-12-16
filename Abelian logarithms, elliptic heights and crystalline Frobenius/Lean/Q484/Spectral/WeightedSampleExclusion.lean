import Q484.Spectral.SampleExclusion
import Q484.Spectral.ChainBound
import Q484.Spectral.LaurentNodes
import Q484.Spectral.GroupedExclusion

namespace Q484.Spectral
open Real NumberField
open scoped Classical

set_option maxHeartbeats 1000000 in
theorem weightedSampleExclusion {K Ω J : Type*} [Fintype J] [Nonempty J] [Field K] [NumberField K]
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
    (X : ChainEntries s d t → K) (C H : J → Type)
    [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (c : J → Polynomial GaussianInt)
    (M : ∀ v, (Fin s → Fin 2) → ℕ → Matrix (C v × H v) (C v × H v) (Polynomial GaussianInt))
    (left : ∀ v, Matrix (EndIndex s d) (C v × H v) (Polynomial GaussianInt))
    (right : ∀ v, Matrix (C v × H v) (EndIndex s d) (Polynomial GaussianInt))
    (l m r : J → ℕ)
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
    (hM : ∀ v w i, i < s → entryDegreeLE (M v w i) (m v))
    (hl : ∀ v, entryDegreeLE (left v) (l v)) (hr : ∀ v, entryDegreeLE (right v) (r v))
    (budget : ∀ v, (c v).natDegree + t * (l v + s*m v + r v) ≤ 2*L)
    (scalar : ∀ ω (M : ∀ i, Matrix (siteBasis s d t i) (siteBasis s d t i) ℂ) V,
      φ ω (contractSites M V) ≤ φ ω V) :
    let p : J → ChainEntries s d t → Polynomial GaussianInt := fun v => weightedChain (c v) (M v) (left v) (right v)
    let Y := identityPower s d t
    let Z := fun j => dyadicTrunc (gaussianSupport L (∑ v, p v j)) (gaussianRealCoeff L (∑ v, p v j)) b
    let G := fun j => (Algebra.trace ℚ K (X j) : ℝ)
    let A := diam * (t * (3 * (s : ℝ) + 2 * (log d / log 2)))
    let w := planeValue φ a Y
    frob (Y - Z - G) ≤ tol → 
    (∀ ω (j : Fin (2*L+1)) (k : Bool) (v : J),
      let z := laurentNodes L j
      let f := if k then gaussianPlus else gaussianMinus
      φ ω (chainOutput (fun u i => (M v u i).map (gaussianEval f (m v) z))
        ((right v).map (gaussianEval f (r v) z)) ((left v).map (gaussianEval f (l v) z))) ≤
          exp ((w - t * γ / 2) * log 2 / a)) →
    0 ≤ w + A → ((3 / log 2) * tol + D⁻¹) * (w + A) ≤ 1 → False := by
  intro p Y Z G A w herr cost size small
  have hp (j : ChainEntries s d t) : (∑ v, p v j).natDegree ≤ 2*L := by
    suffices ∀ S : Finset J, (∑ v ∈ S, p v j).natDegree ≤ 2*L from this Finset.univ
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | @insert v S hv ih =>
      rw [Finset.sum_insert hv]
      exact (Polynomial.natDegree_add_le _ _).trans (max_le
        ((weightedChain_degree (c v) (M v) (left v) (right v) (l v) (m v) (r v)
          (hM v) (hl v) (hr v) j).trans (budget v)) ih)
  refine sampleExclusion L s d t hd diam a U γ ha φ ψ unitφ mono restrict unit add atg
    X p b q hb hq R frac localX tol D hD hbig htol hsmall hu ht hg
    N hL hJ haU hN hp scalar herr ?_ size small
  intro ω j k v
  exact signedChainBound (c v) (M v) (left v) (right v) L (l v) (m v) (r v)
    (laurentNodes L j) (laurentNodes_ne_zero L j) k (φ ω) (scalar ω) _ (cost ω j k v)

end Q484.Spectral
