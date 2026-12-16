import Q484.Quant.Exclusion
import Q484.Main.Dimension
import Q484.Stopping.ShearStability

namespace Q484.Quant
open Filter Q484.Main Q484.Readout Q484.Stopping Q484.Criterion MvPolynomial Module
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [NormedField K]
    [CharZero K] {r u : ℕ} {E : ℝ} {z : ι → K}

private theorem eventual_dimension {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : IsUnit U.det) (b : ι → ℂ) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ n : ℕ in atTop, ∀ W : Submodule ℂ (PowerSpace ι k),
      (∀ v : ι → ℂ, ∀ y ∈ W, tensorShear k v y ∈ W) →
      Metric.infDist (sample k τ U b) (W : Set _) ≤ ((2:ℝ)^(n^5))⁻¹ →
      2 ≤ finrank ℂ W := by
  cases k with
  | zero => omega
  | succ k => exact eventually_two_samples hτ hU b k (show (0 : ι → ℂ) ≠ 1 from zero_ne_one)

/-- Consequences of the moving complementary counts at the actual
polynomials chosen from a putative failure of the measure. -/
theorem QuantitativeInput.moving (x : QuantitativeInput r u E z)
    {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ} (hU : IsUnit U.det)
    (b : ι → ℂ) (hr : 0 < r) (D : ℕ)
    (F : ℕ → Set ((Fin (Fintype.card ι * r) → Letter ι) → ℤ))
    (N : ℕ → ℕ) (hN : Tendsto N atTop atTop)
    (close : ∀ᶠ j in atTop, Metric.infDist (sample (Fintype.card ι * r) τ U b)
      (equationSpace ℂ (F j) : Set _) ≤ ((2:ℝ)^((N j)^5))⁻¹)
    {G I C : ℕ → Type} (s : ∀ j, Finset (G j)) (v : ∀ j, Finset (C j))
    (threshold : ℕ → ℕ) (R : ∀ j, G j → I j → Prop) (A : ∀ j, G j → C j → Prop)
    (tests : ∀ w : ι → ℤ, ∀ᶠ j in atTop,
      (∃ y ∈ equationSpace ℂ (F j),
        tensorShear (Fintype.card ι * r) (fun i => (w i : ℂ)) y ∉ equationSpace ℂ (F j)) →
      ∃ t : Finset (I j), t.Nonempty ∧
        (∀ i ∈ t, (s j).card ≤ 2 * ((s j).filter (fun g => R j g i)).card) ∧
        (∀ g ∈ s j, t.card ≤ 4 * (t.filter (R j g)).card →
          threshold j ≤ ((v j).filter (A j g)).card))
    (upper : ∀ᶠ j in atTop, (v j).Nonempty ∧ ∀ l ∈ v j,
      3 * ((v j).card * ((s j).filter (fun g => A j g l)).card) <
        (s j).card * threshold j) :
    ∀ᶠ j in atTop, 2 ≤ finrank ℂ (equationSpace ℂ (F j)) ∧
      ∀ m : ℕ, N j ≤ m → m ≤ 2*N j → coeffHeight (x.f j) ≤ (m:ℝ)^D →
      ∀ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) → (∀ i, ‖d i‖ ≤ (m:ℝ)^D) →
      ∀ (T : TraceData (aeval z (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j)))
        (equationSpace ℂ (F j)) (x.form j) d
        (fun i => aeval (Option.elim i (fun l => (x.a j l : ℂ)) nodes)
          (MvPolynomial.map (algebraMap ℤ ℚ) (x.f j)))
        (fun i => sample (Fintype.card ι * r) τ U (Option.elim i (fun l => (x.a j l : ℂ)) nodes)) none
        ((2:ℝ)^(m^4))⁻¹), ¬ TraceCongruences T := by
  have stable := eventual_equation_shear (Fintype.card ι * r) atTop F s v threshold A R tests upper
  have hdim := hN.eventually (eventual_dimension hτ hU b (Nat.mul_pos (Fintype.card_pos (α := ι)) hr))
  filter_upwards [stable, close, hdim, hN.eventually (x.exclusion hτ U hU.ne_zero b D)]
    with j hs hc htwo hex
  have inv : ∀ w : ι → ℂ, ∀ y ∈ equationSpace ℂ (F j),
      tensorShear (Fintype.card ι * r) w y ∈ equationSpace ℂ (F j) := fun w y hy => hs y hy w
  exact ⟨htwo _ inv hc, fun m hl hu hH => hex m hl hu j hH _ inv hc⟩

end Q484.Quant
