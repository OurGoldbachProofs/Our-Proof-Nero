import Q484.Main.PrimeStability

namespace Q484.Mixed
open Q484.Main Q484.Stopping Q484.Scales Q484.Readout Filter Finset
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem stable_window (k : ℕ) (τ : ℂ) (U : Matrix ι ι ℂ) (v : ι → ℂ)
    {b d : ℕ} (hd : d = Fintype.card (Fin k → Letter ι))
    {j : ℕ → ℕ} (hj : ∀ᶠ r in atTop, j r < d)
    {a : ℝ} (hb : 0 < b) (ha : 1 / (b : ℝ) ≤ a) (A : ℝ)
    {G : ℕ → Type} [∀ r, Group (G r)] [∀ r, Fintype (G r)] :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r (p : ↥(P r)) => reducedEquationLattice p.val (F r)
    ∀ (B : ∀ r, ∀ p : ↥(P r), Submodule (ZMod p.val) (TensorWord ι k → ZMod p.val))
      [∀ r, ∀ p : ↥(P r), Fintype (B r p →ₗ[ZMod p.val] W r p)]
      (h : ∀ r, ∀ p : ↥(P r), IsCompl (W r p) (B r p)),
    (∀ᶠ r in atTop,
      ∃ ρ : ∀ p : ↥(P r), G r →*
        ((TensorWord ι k → ZMod p.val) ≃ₗ[ZMod p.val] (TensorWord ι k → ZMod p.val)),
      (∀ w : ι → ℤ, ∀ p : ↥(P r), ∃ g : G r,
        ∀ z : TensorWord ι k → ZMod p.val,
          ρ p g z = ((intTensorShear k w).map (Int.castRingHom (ZMod p.val))).mulVec z) ∧
      (∀ z : ∀ p : ↥(P r), B r p →ₗ[ZMod p.val] W r p,
        ((univ.filter (fun g : G r =>
          complementEvent (W r) (B r) (h r) ρ (Q484.Scales.count b r (j r)) g z)).card : ℝ) /
          (univ : Finset (G r)).card ≤ A * (degree b r (j r) : ℝ)^(-a))) →
      ∀ᶠ r in atTop, ∀ z ∈ equationSpace ℂ (F r), ∀ x : ι → ℂ,
        tensorShear k x z ∈ equationSpace ℂ (F r) := by
  intro F P W B _ h good
  obtain ⟨n, hn⟩ := eventually_atTop.mp good
  choose! ρ hρ using hn
  apply prime_stable k τ U v hd hj hb ha A (G := G) B h ρ
  · intro w
    filter_upwards [eventually_ge_atTop n] with r hr
    exact (hρ r hr).1 w
  · filter_upwards [eventually_ge_atTop n] with r hr
    exact (hρ r hr).2

end Q484.Mixed
