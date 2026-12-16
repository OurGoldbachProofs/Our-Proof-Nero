import Q484.Height.PrimeStability
import Q484.Height.MarkReduction
import Q484.Height.StageGrid
import Q484.Height.MarkStability
import Q484.Stopping.Threshold

namespace Q484.Height
open Q484.Criterion MvPolynomial Q484.Crystal Q484.Readout Q484.Stopping Finset Filter
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem residual_of_prime_data {K : Type} [Field K] [CharZero K] (fst snd : J → I) (e n : ℤ) (hn : n ≠ 0)
    (r₀ : ℕ) (w : Col I J → ℂ) (H : ℕ → ℕ → ℤ) (ε : ℕ → ℕ → ℝ)
    (j l : ℕ → ℕ) (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v₀ : I → ℂ × ℂ) (z₀ : J → ℂ)
    (hw : w = markNormalized fst snd (e:ℂ) (n:ℂ) U v₀ z₀ 0 0)
    (p₀ : MvPolynomial (MarkIndex I J) ℚ) (fp : K)
    (anchor : MarkIndex I J → ℤ) (Φ : MarkPower I J r₀ →L[ℂ] ℂ)
    (deg : ℕ) (scale : ℕ → ℕ) (growth : Tendsto scale atTop atTop)
    (prev : ∀ᶠ t : ℕ in atTop, ∀ i < j t,
      H t i ≤ ((2^((scale t)^4) : ℕ) : ℤ) ∧ ε t i ≤ ((2:ℝ)^(2*(scale t)^5))⁻¹)
    (arithmetic : ∀ᶠ t : ℕ in atTop, ∃ m, scale t ≤ m ∧ m ≤ 2*scale t ∧
      ∃ (N : ℕ) (nodes : Option (Fin N) → MarkIndex I J → ℂ) (d : Option (Fin N) → ℂ),
        nodes none = (fun i => (anchor i : ℂ)) ∧ (∀ i, ‖d i‖ ≤ (m:ℝ)^deg) ∧
        (∀ i y, ‖nodes i y‖ ≤ (m:ℝ)^deg) ∧
        Nonempty (TraceData fp (markedStage r₀ w (H t) (ε t) (j t))
          Φ d (fun i => aeval (nodes i) p₀) (fun i => markedSample r₀ U (nodes i)) none
          (((2:ℝ)^(m^4))⁻¹)))
    (hH : ∀ᶠ t in atTop, ∀ i < j t, H t i ≤ (2:ℤ)^(l t))
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + l t * (Fintype.card (MarkWord I J (2*r₀))+1)) ≤ (pool t).card)
    {G : ℕ → Type} [∀ t, Group (G t)] [∀ t, Fintype (G t)]
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a A₀ : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :
    let F := fun t => stageForms (symmetryForms (Col I J) (2*r₀)) (pureCoordinates (2*r₀) w)
      (H t) (ε t) (j t)
    let W := fun t (p : ↥(pool t)) => reducedEquationLattice p.val (F t)
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I J (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] W t p)]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl (W t p) (B t p))
      (ρ : ∀ t, ∀ p : ↥(pool t), G t →*
        ((MarkWord I J (2*r₀) → ZMod p.val) ≃ₗ[ZMod p.val] (MarkWord I J (2*r₀) → ZMod p.val))),
      (∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
        ∀ (u₀ : I → ZMod p.val × ZMod p.val) (c₀ : J → ZMod p.val),
          ∃ g : G t, ∀ y, ρ t p g y =
            (Matrix.of (fun i j : MarkWord I J (2*r₀) =>
              ∏ s, markFieldMatrix fst snd (e:ZMod p.val) (n:ZMod p.val) u₀ c₀
                (i s) (j s))).mulVec y) →
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] W t p,
        ((univ.filter (fun g : G t => complementEvent (W t) (B t) (h t) (ρ t) (r t) g z)).card : ℝ) /
          (univ : Finset (G t)).card ≤ A₀ * D t ^ (-a)) →
      ∀ L : ℕ, ∃ m ≥ L, Nonempty (MarkedResidual fst snd (e:ℂ) (n:ℂ)
        U v₀ z₀ p₀ fp anchor r₀ Φ deg m) := by
  intro F W B _ h ρ hρ upper
  have stable := prime_stability fst snd e n hn (2*r₀) w H ε j l pool hH hp many
    r u b x D c a A₀ hc ha hD budget B h ρ (by
      intro v A he
      filter_upwards [hρ] with t ht
      intro p
      exact mark_modular_test fst snd e n hn (2*r₀) v A he (ht p).1
        (fun g y => ρ t p g y) (ht p).2) upper
  subst w
  exact residual_of_stages fst snd (e:ℂ) (n:ℂ) U v₀ z₀ p₀ fp anchor r₀ Φ deg H ε j
    scale growth prev stable arithmetic

end Q484.Height
