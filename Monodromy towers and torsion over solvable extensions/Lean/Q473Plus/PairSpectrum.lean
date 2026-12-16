import Q473Plus.Exact.PairScaling
import Q473Plus.NormalizedSpectrum
import Q473Plus.ActiveCoordinates
import Q473Plus.Exact.ColumnBasisGeneratorSpectrum
import Q473Plus.FixedLaw

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology

variable {p g d : ℕ} [Fact p.Prime]

theorem pair_spectrum (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S I J : Type} [Finite S] [Fintype I] [DecidableEq I] [Finite J]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p]) (ua : U * A = 1)
    (u : ℕ → S) {q : ℕ} (hq : 0 < q) (cycle : ∀ᶠ n in atTop, u (n+q) = u n)
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : I → ℕ → ℚ)
    (pos : ∀ k, 0 ≤ ρ k) (per : ∀ k, Function.Periodic (β k) q)
    (depth : ∀ k, ∀ᶠ n in atTop, (D n k : ℚ) = ρ k * 2^n + β k n)
    (T : Fin (2*g) → Finset I) (ht : ∀ j, (T j).Nonempty)
    (sorted : Monotone (fun j => (T j).inf' (ht j) ρ))
    (v : S → J → I → Fin (2*g) → ℚ_[p])
    (gen : ∀ᶠ n in atTop, (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ k, (p : ℚ_[p]) ^ D n k • v (u n) j k))
    (support : ∀ s j k l, (U *ᵥ v s j k) l ≠ 0 → k ∈ T l)
    (W : Submodule ℤ_[p] (Fin (2*g) → ℚ_[p])) (hw : (W : Set (Fin (2*g) → ℚ_[p])) ∈ 𝓝 0)
    (inside : ∀ᶠ n in atTop, W ≤
      ((integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-((T j).inf' (ht j) (D n)))) * U)).restrictScalars
            ℤ_[p])) :
    LocalSpectrum i.variety p := by
  obtain ⟨phase,b,c,hp,hu,hd,hc⟩ := active_refinement u hq cycle D ρ β per depth T ht
  let e (n : ℕ) (j : Fin (2*g)) := (T j).inf' (ht j) (D n)
  let r (j : Fin (2*g)) := (T j).inf' (ht j) ρ
  have inc : ∀ j, ∀ k ∈ T j, r j ≤ ρ k := fun _ _ hk => Finset.inf'_le _ hk
  obtain ⟨F,hF⟩ := pair_stability U phase D e ρ r b c T inc hd hc
    (fun n => (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
      (actualCoordinates analytic p i)).range n).map integralInclusion)
    (fun s => v s.1) (by simpa only [hu] using gen) (fun s => support s.1) W hw inside
  exact localSpectrum_of_normalized analytic i A U ua phase hq hp e r c sorted
    (fun j => Finset.le_inf' (ht j) _ (fun k _ => pos k)) hc F hF
end Q473Plus
