import Q484.Height.MarkedChoice
import Q484.HeightGrid.UpperStage

namespace Q484.Height
open Q484.Main Q484.Criterion Q484.Crystal Q484.Readout Q484.Stopping Q484.Upper Filter
open scoped Classical
variable {I J : Type} [Finite I] [Finite J]
variable [Fintype (Col I J)] [DecidableEq (Col I J)]

set_option maxHeartbeats 2400000
set_option maxRecDepth 4096

inductive StoppedOrbit (row col : J → I) (e n : ℤ) (r₀ : ℕ) (w : Col I J → ℂ) (H : ℕ → ℕ → ℤ) (j : ℕ → ℕ) : Prop where
  | mk (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
    (hp : ∀ᶠ t in atTop, (pool t).Nonempty)
    (many : ∀ q : ℕ, ∀ᶠ t in atTop,
      2*(q + t * (Fintype.card (MarkWord I J (2*r₀))+1)) ≤ (pool t).card)
    {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ t, Field (L t)] [∀ t, NumberField (L t)]
    [∀ t, Algebra K (L t)] [∀ t, IsScalarTower ℚ K (L t)]
    [∀ t, FiniteDimensional K (L t)] [∀ t, IsGalois K (L t)]
    [∀ t, Fintype (L t ≃ₐ[K] L t)]
    {N q : ℕ → ℕ} [∀ t, NeZero (N t)]
    (hq : ∀ t, q t ∣ N t) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
    (base : MarkWord I J (2*r₀))
    (σ : ∀ t, (L t ≃ₐ[K] L t) →* CoordinateAut (MarkWord I J (2*r₀)) (N t))
    (y : ℕ → ℕ)
    (r u : ℕ → ℕ) (b x D : ℕ → ℝ) (c a : ℝ)
    (hc : 0 < c) (ha : 0 < a) (hD : Tendsto D atTop atTop)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (budget : ∀ᶠ t in atTop, 8 * (r t * u t) ≤ (pool t).card ∧
      (∀ p ∈ pool t, b t ≤ 1 / (p:ℝ)) ∧ 0 ≤ x t ∧ x t ≤ 1 ∧
      x t ≤ u t * b t ∧ c * D t ^ (-a / 2) ≤ (x t / 2) ^ (r t)) :
    ∀ (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (MarkWord I J (2*r₀) → ZMod p.val))
      [∀ t, ∀ p : ↥(pool t), Fintype (B t p →ₗ[ZMod p.val] (reducedEquationLattice p.val (stageForms (symmetryForms (Col I J) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I J (2*r₀))) t) (j t))))]
      (h : ∀ t, ∀ p : ↥(pool t), IsCompl ((reducedEquationLattice p.val (stageForms (symmetryForms (Col I J) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I J (2*r₀))) t) (j t)))) (B t p)),
      (∀ᶠ t in atTop, ∀ p : ↥(pool t), (n : ZMod p.val) ≠ 0 ∧
        ∀ (u₀ : I → ZMod p.val × ZMod p.val) (c₀ : J → ZMod p.val),
          ∃ g : L t ≃ₐ[K] L t, ∀ y, reduceRepresentation (hd t p) (σ t) g y =
            (Matrix.of (fun i j : MarkWord I J (2*r₀) =>
              ∏ s, markFieldMatrix row col (e:ZMod p.val) (n:ZMod p.val) u₀ c₀
                (i s) (j s))).mulVec y) →
      (∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] (reducedEquationLattice p.val (stageForms (symmetryForms (Col I J) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I J (2*r₀))) t) (j t))),
        Nonempty (NodeOrbitData base (pool t) (hq t) (hd t) (stageForms (symmetryForms (Col I J) (2*r₀)) (pureCoordinates (2*r₀) w) (H t) (stageError (Fintype.card (MarkWord I J (2*r₀))) t) (j t)) (B t) (h t)
          (σ t) (r t) (y t) z (D t ^ (-a)))) →
      StoppedOrbit row col e n r₀ w H j

theorem StoppedOrbit.stable {row col : J → I} {e n : ℤ} {r₀ : ℕ} {w : Col I J → ℂ} {H : ℕ → ℕ → ℤ} {j : ℕ → ℕ}
    (o : StoppedOrbit row col e n r₀ w H j) (hn : n ≠ 0)
    (hH : ∀ᶠ l : ℕ in atTop, ∀ i < (Fintype.card (MarkWord I J (2*r₀))), H l i ≤ (2:ℤ)^l)
    (stop : ∀ᶠ l in atTop, markStopped r₀ (Fintype.card (MarkWord I J (2*r₀))) w (H l) l (j l)) :
    let W := fun l => markedStage r₀ w (H l) (stageError (Fintype.card (MarkWord I J (2*r₀))) l) (j l)
    ∀ᶠ l in atTop, ∀ u b, ∀ y ∈ W l,
      tensorAction (2*r₀) (markMatrix row col (e:ℂ) (n:ℂ) u b) y ∈ W l := by
  have hsmall : ∀ᶠ l : ℕ in atTop, ∀ i < j l, H l i ≤ (2:ℤ)^l := by
    filter_upwards [hH, stop] with l hl hs i hi
    exact hl i (lt_trans hi hs.1)
  cases o with
  | @mk pool primes hp many K _ _ L _ _ _ _ _ _ _ N q _ hq hd base σ y r u b x D c a hc ha hD bounds budget B _ h hρ models =>
    exact markedStage_stable_of_nodes row col e n hn r₀ w H (stageError (Fintype.card (MarkWord I J (2*r₀)))) j id
      pool hsmall hp many hq hd base σ y r u b x D c a hc ha hD bounds budget B h hρ models

end Q484.Height

