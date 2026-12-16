import Q484.Upper.Actual
import Q484.Upper.NodeData

namespace Q484.Height
open Q484.Main Q484.Stopping Q484.Upper Finset Filter
open scoped Classical
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

variable {κ : Type} [Fintype κ] [DecidableEq κ] (e : κ)
  (pool : ℕ → Finset ℕ) [∀ t, ∀ p : ↥(pool t), Fact p.val.Prime]
  {N q : ℕ → ℕ} [∀ t, NeZero (N t)]
  (hq : ∀ t, q t ∣ N t) (hd : ∀ t, ∀ p : ↥(pool t), p.val ∣ N t)
  (F : ℕ → Set (κ → ℤ))
  (B : ∀ t, ∀ p : ↥(pool t), Submodule (ZMod p.val) (κ → ZMod p.val))
  (h : ∀ t, ∀ p : ↥(pool t), IsCompl (reducedEquationLattice p.val (F t)) (B t p))
  (r y : ℕ → ℕ) (D : ℕ → ℝ) (a : ℝ)

theorem prime_upper_of_frequency {G : ℕ → Type} [∀ t, Group (G t)] [∀ t, Fintype (G t)]
    (σ : ∀ t, G t →* CoordinateAut κ (N t)) (degree : ℕ → ℝ) (A₀ : ℝ)
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ (∀ p ∈ pool t, y t ≤ p) ∧
      degree t = A₀ * (Fintype.card (G t) : ℝ))
    (counts : ∀ᶠ t in atTop,
      ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] reducedEquationLattice p.val (F t),
      ∀ s : Finset (G t), (∀ g ∈ s, g ≠ 1 ∧ FrequencyBudget
        ((samplingSubgroup e (pool t) (hq t) (hd t) (fun p => pulledGraph (h t p) (z p))).map
          (σ t g).toAddEquiv.toAddMonoidHom)
        ((integralSolutions (F t)).toAddSubgroup.map (reduceIntegral (N t))) (y t ^ r t)) →
      (s.card : ℝ) < D t ^ (-a) * degree t) :
    ∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] reducedEquationLattice p.val (F t),
      ((univ.filter (fun g : G t => complementEvent
        (fun p : ↥(pool t) => reducedEquationLattice p.val (F t)) (B t) (h t)
        (fun p => reduceRepresentation (hd t p) (σ t)) (r t) g z)).card : ℝ) /
          (univ : Finset (G t)).card ≤ A₀ * D t ^ (-a) := by
  filter_upwards [bounds, counts] with t ht hc
  obtain ⟨hr, hy, hp, hdeg⟩ := ht
  intro z
  exact (actual_event_upper e (pool t) (hq t) (hd t) (F t) (B t) (h t) (σ t)
    (r t) z (y t) hr hy hp _ _ _ hdeg (hc z)).le

theorem prime_upper_of_nodes {K : Type} [Field K] [NumberField K]
    {L : ℕ → Type} [∀ t, Field (L t)] [∀ t, NumberField (L t)]
    [∀ t, Algebra K (L t)] [∀ t, IsScalarTower ℚ K (L t)]
    [∀ t, FiniteDimensional K (L t)] [∀ t, IsGalois K (L t)]
    [∀ t, Fintype (L t ≃ₐ[K] L t)]
    (σ : ∀ t, (L t ≃ₐ[K] L t) →* CoordinateAut κ (N t))
    (bounds : ∀ᶠ t in atTop, 0 < r t ∧ 0 < y t ∧ ∀ p ∈ pool t, y t ≤ p)
    (models : ∀ᶠ t in atTop,
      ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] reducedEquationLattice p.val (F t),
      Nonempty (NodeOrbitData e (pool t) (hq t) (hd t) (F t) (B t) (h t)
        (σ t) (r t) (y t) z (D t ^ (-a)))) :
    ∀ᶠ t in atTop, ∀ z : ∀ p : ↥(pool t), B t p →ₗ[ZMod p.val] reducedEquationLattice p.val (F t),
      ((univ.filter (fun g : L t ≃ₐ[K] L t => complementEvent
        (fun p : ↥(pool t) => reducedEquationLattice p.val (F t)) (B t) (h t)
        (fun p => reduceRepresentation (hd t p) (σ t)) (r t) g z)).card : ℝ) /
          (univ : Finset (L t ≃ₐ[K] L t)).card ≤ (Module.finrank ℚ K : ℝ) * D t ^ (-a) := by
  filter_upwards [bounds, models] with t ht hm
  obtain ⟨hr, hy, hp⟩ := ht
  intro z
  obtain ⟨cert⟩ := hm z
  exact NodeOrbitData.upper e (pool t) (hq t) (hd t) (F t) (B t) (h t) (σ t)
    (r t) (y t) z _ hr hy hp cert

end Q484.Height
