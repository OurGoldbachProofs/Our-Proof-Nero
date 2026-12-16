import Q473Plus.Exact.SmithSpectrum
import Q473Plus.Exact.QuotientTower
import Q473Plus.ActualCoordinates

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter
variable {p g d : ℕ} [Fact p.Prime]

theorem spectrum_of_phases (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S : Type} [Finite S]
    (A B U V : S → Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p])
    (ua : ∀ s, U s * A s = 1) (bv : ∀ s, B s * V s = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin (2*g) → ℤ) (a : ℕ → Fin (2*g) → ℕ)
    (r : Fin (2*g) → ℚ) (b : S → Fin (2*g) → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (smith : ∀ᶠ n in atTop, smithPresentation
      (A (phase n) * diagonal (fun j => (p : ℚ_[p]) ^ e n j) * B (phase n))
      (fun j => (a n j : ℤ)))
    (bases : ∀ᶠ n in atTop, ∃ v : Module.Basis (Fin (2*g)) ℤ_[p] (Fin (2*g) → ℤ_[p]),
      integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n =
      Submodule.span ℤ_[p] (Set.range fun j => (p : ℤ_[p]) ^ a n j • v j)) :
    ∃ c : Fin (2*g) → ℕ → ℚ, (∀ j, Function.Periodic (c j) q) ∧
      ∀ᶠ n in atTop, Nonempty (PrimaryTower i.variety p n ≃+ (∀ j, ZMod (p ^ a n j))) ∧
        ∀ j, (a n j : ℚ) = r j * 2^n + c j n := by
  choose c hc h using smithSpectrum A B U V ua bv phase hq cycle e
    (fun n j => (a n j : ℤ)) r b hr law smith
  refine ⟨c,hc,?_⟩
  filter_upwards [bases, eventually_all.mpr h] with n hn he
  obtain ⟨v,hv⟩ := hn
  exact ⟨⟨primaryInvariantFactors i.variety (actualCoordinates analytic p i) n v (a n) hv⟩,
    fun j => by simpa using he j⟩
end Q473Plus
