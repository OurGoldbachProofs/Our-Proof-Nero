import Q484.Spectral.WeightedNetwork
import Q484.Spectral.LaurentNodes

namespace Q484.Upper
open Q484.Spectral Polynomial
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem weightedNodes {K J : Type} {s d : ℕ} (t N : ℕ)
    {C H : J → Type} [∀ v, Fintype (C v)] [∀ v, Fintype (H v)]
    [∀ v, DecidableEq (C v)] [∀ v, DecidableEq (H v)]
    (q : K → J → GaussianInt[X])
    (M : K → ∀ v, (Fin s → Fin 2) → ℕ →
      Matrix (C v × H v) (C v × H v) GaussianInt[X])
    (L : K → ∀ v, Matrix (EndIndex s d) (C v × H v) GaussianInt[X])
    (R : K → ∀ v, Matrix (C v × H v) (EndIndex s d) GaussianInt[X])
    (l m r : J → ℕ) :
    let ev := fun (j : Fin (2*N+1)) (k : Bool) (a : ℕ) =>
      gaussianEval (if k then gaussianPlus else gaussianMinus) a (laurentNodes N j)
    let U := fun ξ v j k w i => (M ξ v w i).map (ev j k (m v))
    let P := fun ξ v j k => (R ξ v).map (ev j k (r v))
    let Q := fun ξ v j k => (L ξ v).map (ev j k (l v))
    let arrays := fun ξ v j k => chainOutput (t := t) (U ξ v j k) (P ξ v j k) (Q ξ v j k)
    let coef := fun ξ v j k => ev j k N (q ξ v) * laurentNodes N j ^ (t*(l v+s*m v+r v))
    let T := fun ξ v j k (a : Fin t × (Fin s ⊕ Bool)) =>
      chainFactor (U ξ v j k) (P ξ v j k) (Q ξ v j k) a.2
    (∀ ξ v j k, signedEvaluation (t := t) (weightedChain (q ξ v) (M ξ v) (L ξ v) (R ξ v))
      N (laurentNodes N j) k = coef ξ v j k • arrays ξ v j k) ∧
    ∃ B : K → ∀ v, Fin (2*N+1) → Bool → ∀ i, Matrix (extendedBasis s d t i)
        (Fin t × (Fin s ⊕ Bool) → transferInput s d (C v) (H v) i) ℂ,
      ∀ ξ v j k, extendTensor (arrays ξ v j k) = contractSites (B ξ v j k)
        (siteProduct (d := fun _ => transferInput s d (C v) (H v)) (T ξ v j k)) := by
  intro ev U P Q arrays coef T
  have h (ξ : K) (v : J) (j : Fin (2*N+1)) (k : Bool) :=
    weightedNetwork t (q ξ v) (M ξ v) (L ξ v) (R ξ v) N (l v) (m v) (r v)
      (laurentNodes N j) (laurentNodes_ne_zero N j) k
  exact ⟨fun ξ v j k => (h ξ v j k).1,
    fun ξ v j k => Classical.choose (h ξ v j k).2,
    fun ξ v j k => Classical.choose_spec (h ξ v j k).2⟩

end Q484.Upper
