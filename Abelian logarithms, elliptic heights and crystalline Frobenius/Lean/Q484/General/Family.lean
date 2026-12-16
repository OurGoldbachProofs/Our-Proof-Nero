import Q484.General.Tests
import Q484.General.Prime

namespace Q484.General
open Q484.Scales Q484.Stopping Q484.Main Q484.Readout Filter Finset
open scoped Classical
variable {κ θ : Type} [Fintype κ] [DecidableEq κ] [Fintype θ] [DecidableEq θ]

theorem family_stable (F : ℕ → Set (κ → ℤ)) (T : Matrix κ κ (MvPolynomial θ ℤ)) (hT : T.det ≠ 0)
    {b d : ℕ} (hd : d = Fintype.card κ)
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    (hrows : ∀ᶠ r in atTop, ∀ f ∈ F r, ∀ i, (f i).natAbs ≤ 2^prevBits b r (j r))
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (κ → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p))
      (ρ : ∀ r, ∀ p : ↥(P r), G r →*
        ((κ → ZMod p.val) ≃ₗ[ZMod p.val] (κ → ZMod p.val))),
      (∀ u : θ → ℤ, (T.map (MvPolynomial.eval u)).det ≠ 0 → ∀ᶠ r in atTop, ∀ p : ↥(P r), ∃ (g : G r) (c : ZMod p.val),
        ∀ z : κ → ZMod p.val,
          ((T.map (MvPolynomial.eval u)).map (Int.castRingHom (ZMod p.val))).mulVec z = c • ρ r p g z) →
      (∀ᶠ r in atTop, ∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) (ρ r) (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-a)) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : θ → ℂ,
        (T.map (MvPolynomial.eval₂Hom (Int.castRingHom ℂ) x)).mulVec z ∈ equationSpace ℂ (F r) := by
  intro P W B _ h ρ hρ upper
  apply eventual_matrix_invariance T hT atTop (fun r => equationSpace ℂ (F r))
  intro u hu
  exact Q484.General.prime_stable F (T.map (MvPolynomial.eval u)) hd hj hrows hb ha A
    B h ρ (hρ u hu) upper

end Q484.General
