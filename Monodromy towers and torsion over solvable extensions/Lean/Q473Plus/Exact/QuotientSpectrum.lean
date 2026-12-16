import Q473Plus.Exact.QuotientPresentation
import Q473Plus.Exact.QuotientTower
import Q473Plus.ActualCoordinates

namespace Q473Plus
open Q473.Main Q473.Fields Q473.PrimeBridge Q473.ModelBridge Q473.Variety
open Exact Matrix Filter
variable {p g d : ℕ} [Fact p.Prime]

theorem spectrum_of_columns (analytic : GeometricUniformisation)
    (i : Member g d) [∀ h, Finite (PrimaryTower i.variety p h)]
    {S : Type} [Finite S]
    (A B U V : S → Matrix (Fin (2*g)) (Fin (2*g)) ℚ_[p])
    (ua : ∀ s, U s * A s = 1) (bv : ∀ s, B s * V s = 1)
    (phase : ℕ → S) {q : ℕ} (hq : 0 < q)
    (cycle : ∀ᶠ n in atTop, phase (n+q) = phase n)
    (e : ℕ → Fin (2*g) → ℤ)
    (r : Fin (2*g) → ℚ) (b : S → Fin (2*g) → ℚ)
    (hr : Monotone r)
    (law : ∀ᶠ n in atTop, ∀ j, (e n j : ℚ) = r j * 2^n + b (phase n) j)
    (columns : ∀ᶠ n in atTop, columnLattice
      (A (phase n) * diagonal (fun j => (p : ℚ_[p]) ^ e n j) * B (phase n)) =
      (integralCoinvariants (LayerCoordinates.representation (Gal i.K)
        (actualCoordinates analytic p i)).range n).map integralInclusion) :
    ∃ (a : ℕ → Fin (2*g) → ℕ) (c : Fin (2*g) → ℕ → ℚ),
      (∀ n, Monotone (a n)) ∧
      (∀ n, Nonempty (PrimaryTower i.variety p n ≃+ (∀ j, ZMod (p ^ a n j)))) ∧
      (∀ j, Function.Periodic (c j) q) ∧
      ∀ᶠ n in atTop, ∀ j, (a n j : ℚ) = r j * 2^n + c j n := by
  choose v a ha hv hgroup using
    fun n => primaryOrderedFactors i.variety (actualCoordinates analytic p i) n
  have smith : ∀ᶠ n in atTop, smithPresentation
      (A (phase n) * diagonal (fun j => (p : ℚ_[p]) ^ e n j) * B (phase n))
      (fun j => (a n j : ℤ)) := by
    filter_upwards [columns] with n hn
    exact smithPresentation_of_basis _ _ (v n) (a n) (ha n) (hv n) hn
  choose c hc h using smithSpectrum A B U V ua bv phase hq cycle e
    (fun n j => (a n j : ℤ)) r b hr law smith
  refine ⟨a,c,ha,hgroup,hc,?_⟩
  filter_upwards [eventually_all.mpr h] with n he
  exact fun j => by simpa using he j

end Q473Plus
