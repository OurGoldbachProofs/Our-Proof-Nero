import Q473Plus.Exact.ColumnBasisNormalized
import Q473Plus.Exact.ColumnBasisGenerators


namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter Topology
variable {p g d : ℕ} [Fact p.Prime]

theorem spectrum_of_generators (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S : Type} [Finite S]
    (A U : Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p])
    (ua : U * A = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin (2*g) → ℤ)
    (r : Fin (2*g) → ℚ) (b : S → Fin (2*g) → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    {I J : Type*} [Fintype I] [Finite J]
    (v : S → J → I → Fin (2*g) → ℚ_[p]) (t : I → Fin (2*g))
    (D : ℕ → I → ℤ) (ρ : I → ℚ) (β : S → I → ℚ)
    (nonneg : ∀ k, r (t k) ≤ ρ k)
    (depth : ∀ᶠ n in atTop, ∀ k, (D n k : ℚ) = ρ k * 2^n + β (phase n) k)
    (gen : ∀ᶠ n in atTop, (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion =
      Submodule.span ℤ_[p] (Set.range fun j => ∑ k, (p : ℚ_[p]) ^ D n k • v (phase n) j k))
    (support : ∀ᶠ n in atTop, ∀ j k l,
      (U *ᵥ v (phase n) j k) l ≠ 0 → e n l = e n (t k))
    (W : Submodule ℤ_[p] (Fin (2*g) → ℚ_[p])) (hw : (W : Set (Fin (2*g) → ℚ_[p])) ∈ 𝓝 0)
    (inside : ∀ᶠ n in atTop, W ≤
      ((integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion).map
          ((Matrix.toLin' (diagonal (fun j => (p : ℚ_[p]) ^ (-e n j)) * U)).restrictScalars
            ℤ_[p])) :
    ∃ (a : ℕ → Fin (2*g) → ℕ) (c : Fin (2*g) → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧
      (∀ n, Nonempty (PrimaryTower i.variety p n ≃+ (∀ j, ZMod (p ^ a n j)))) ∧
      (∀ j, Function.Periodic (c j) q) ∧
      ∀ᶠ n in atTop, ∀ j, (a n j : ℚ) = r j * 2^n + c j n := by
  obtain ⟨L,hn⟩ := stableScaledGenerators U phase e r b law
    (fun n => (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
      (actualCoordinates analytic p i)).range n).map integralInclusion)
    v t D ρ β nonneg depth gen support W hw inside
  exact spectrum_of_normalized_lattices analytic i A U ua phase hq cycle e r b hr law L hn

end Q473Plus
