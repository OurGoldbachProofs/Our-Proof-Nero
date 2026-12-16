import Q484.Main.StoppingGrid
import Q484.Main.Dimension
import Q484.Stopping.ShearStability

namespace Q484.Main
open Filter MvPolynomial Q484.Readout Q484.Criterion Q484.Stopping Module
open scoped Classical
variable {ι K : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι] [Field K]

/-- The final passage in §4 with a moving system of integral equations.
The counts are for each fixed integer parameter separately. The arithmetic
construction is invoked only for spaces of dimension at least two. -/
theorem moving_grid {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0) {U : Matrix ι ι ℂ}
    (hU : IsUnit U.det) (b : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (fp : K) (Φ : PowerSpace ι (k+1) →L[ℂ] ℂ)
    (hne : Φ (sample (k+1) τ U (fun i => (a i : ℂ))) ≠ 0) (D : ℕ)
    (F : ℕ → Set ((Fin (k+1) → Letter ι) → ℤ)) (N : ℕ → ℕ)
    (hN : Tendsto N atTop atTop)
    (close : ∀ᶠ j in atTop, Metric.infDist (sample (k+1) τ U b)
      (equationSpace ℂ (F j) : Set _) ≤ ((2:ℝ)^((N j)^5))⁻¹)
    {G I C : ℕ → Type} (s : ∀ j, Finset (G j)) (u : ∀ j, Finset (C j))
    (threshold : ℕ → ℕ) (E : ∀ j, G j → C j → Prop)
    (R : ∀ j, G j → I j → Prop)
    (tests : ∀ w : ι → ℤ, ∀ᶠ j in atTop,
      (∃ v ∈ equationSpace ℂ (F j),
        tensorShear (k+1) (fun i => (w i : ℂ)) v ∉ equationSpace ℂ (F j)) →
      ∃ t : Finset (I j), t.Nonempty ∧
        (∀ i ∈ t, (s j).card ≤ 2 * ((s j).filter (fun g => R j g i)).card) ∧
        (∀ g ∈ s j, t.card ≤ 4 * (t.filter (R j g)).card →
          threshold j ≤ ((u j).filter (E j g)).card))
    (upper : ∀ᶠ j in atTop, (u j).Nonempty ∧ ∀ c ∈ u j,
      3 * ((u j).card * ((s j).filter (fun g => E j g c)).card) <
        (s j).card * threshold j)
    (trace : ∀ᶠ j in atTop, 2 ≤ finrank ℂ (equationSpace ℂ (F j)) →
      ∃ m : ℕ, N j ≤ m ∧ m ≤ 2*N j ∧
      ∃ (count : ℕ) (nodes : Fin count → ι → ℂ) (d : Option (Fin count) → ℂ),
      (∀ i, ‖nodes i‖ ≤ (m:ℝ)^D) ∧ (∀ i, ‖d i‖ ≤ (m:ℝ)^D) ∧
      Nonempty (TraceData fp (equationSpace ℂ (F j)) Φ d
        (fun i => aeval (Option.elim i (fun l => (a l : ℂ)) nodes) f)
        (fun i => sample (k+1) τ U (Option.elim i (fun l => (a l : ℂ)) nodes)) none
        ((2:ℝ)^(m^4))⁻¹)) :
    Nonempty (GridLevel (k+1) τ U b f a fp Φ) := by
  have stable := eventual_equation_shear (k+1) atTop F s u threshold E R tests upper
  have hdim := hN.eventually (eventually_two_samples hτ hU b k
    (show (0 : ι → ℂ) ≠ 1 from zero_ne_one))
  have hg := hN.eventually (eventually_grid τ U b f a fp Φ hne D)
  obtain ⟨j, hs, hc, ht, htwo, hgrid⟩ :=
    (stable.and (close.and (trace.and (hdim.and hg)))).exists
  have inv : ∀ w : ι → ℂ, ∀ x ∈ equationSpace ℂ (F j),
      tensorShear (k+1) w x ∈ equationSpace ℂ (F j) := fun w x hx => hs x hx w
  obtain ⟨m, hl, hu, count, nodes, d, hnodes, hd, ⟨T⟩⟩ := ht (htwo _ inv hc)
  exact hgrid m hl hu _ inv hc count nodes d hnodes hd T

end Q484.Main
