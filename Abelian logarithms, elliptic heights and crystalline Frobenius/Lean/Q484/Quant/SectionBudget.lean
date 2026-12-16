import Q484.Quant.SectionDimension
import Q484.Stopping.SmallerBudget

namespace Q484.Quant.QuantitativeInput
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Upper
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [NormedField K] [CharZero K]
    {r u : ℕ} {E : ℝ} {z : ι → K} (x : QuantitativeInput r u E z)

theorem section_budget {τ : ℂ} (hτ : τ ≠ 0) (U : Matrix ι ι ℂ) (hu : U.det ≠ 0)
    (b : ι → ℂ) (D : ℕ) :
    ∀ᶠ n : ℕ in atTop, ∀ m : ℕ, n ≤ m → m ≤ 2*n →
    ∀ j, coeffHeight (x.f j) ≤ (m:ℝ)^D →
    ∀ F : Set ((Fin (Fintype.card ι * r) → Letter ι) → ℤ),
    (∀ v : ι → ℂ, ∀ y ∈ equationSpace ℂ F,
      tensorShear (Fintype.card ι * r) v y ∈ equationSpace ℂ F) →
    Metric.infDist (sample (Fintype.card ι * r) τ U b) (equationSpace ℂ F : Set _) ≤
      ((2:ℝ)^(n^5))⁻¹ →
    let V := equationSpace ℚ F ⊓ LinearMap.ker (integralForm ℚ (x.c j))
    ∀ (e : Fin (Fintype.card ι * r) → Letter ι) (pool : Finset ℕ)
      [∀ p : ↥pool, Fact p.val.Prime] {N q : ℕ} [NeZero N]
      (hqN : q ∣ N) (hd : ∀ l : ↥pool, l.val ∣ N) (G : Type) [Group G]
      (B : ∀ p : ↥pool, Submodule (ZMod p.val)
        ((Fin (Fintype.card ι * r) → Letter ι) → ZMod p.val))
      (h : ∀ p : ↥pool, IsCompl (reducedEquationLattice p.val F) (B p))
      (σ : G →* CoordinateAut (Fin (Fintype.card ι * r) → Letter ι) N) (g : G)
      (t : ∀ p : ↥pool, B p →ₗ[ZMod p.val] reducedEquationLattice p.val F),
      FrequencyBudget ((samplingSubgroup e pool hqN hd (fun p => pulledGraph (h p) (t p))).map
        (σ g).toAddEquiv.toAddMonoidHom)
        ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (∏ l ∈ pool, l) := by
  filter_upwards [x.section_rank hτ U hu b D] with n hn
  intro m hl hm j hH F hs hc V e pool _ N q _ hqN hd G _ B h σ g t
  exact rational_smaller_budget e pool hqN hd F B h σ g t V
    (hn m hl hm j hH F hs hc).2 _ le_rfl

end Q484.Quant.QuantitativeInput
