import Q484.Criterion.JetSection

namespace Q484.Criterion
open Filter MvPolynomial Q484.Main Q484.Readout Q484.Stopping Q484.Scales Module
open scoped Classical
variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem selected_sections {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (Φ : PowerSpace ι k →L[ℂ] ℂ) (c : ℂ) (hc : c ≠ 0)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ x, Φ (sample k τ U x) = c * aeval x f) (D : ℕ)
    {p b d : ℕ} {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r => equationSpace ℂ (F r)
    (∀ᶠ r in atTop, ∀ z ∈ W r, ∀ x : ι → ℂ, tensorShear k x z ∈ W r) →
    ∀ᶠ r in atTop, let m := sampledIndex (F r) (P r) (q r)
      W r ⊓ LinearMap.ker Φ.toLinearMap < W r ∧
      ∀ L : ℕ, L ≤ m^D → ∃ y : Option (ι → Fin L) → PowerSpace ι k,
        (∀ i, y i ∈ W r) ∧ (∀ i, Φ (y i) = 0) ∧
        ∀ i, ‖gridJet k τ U f a i - y i‖ ≤ ((2:ℝ)^(m^4))⁻¹ := by
  intro F P W stable
  have approx := hN.eventually (eventually_jet_section hτ U v f a Φ c hc ha read D)
  filter_upwards [h, stable, approx] with r hr hs happ
  obtain ⟨_,_,_,hl,hu,_⟩ := hr.sampling
  obtain ⟨strict, near⟩ := happ _ hl hu (W r) (fun x z hz => hs z hz x) hr.close
  refine ⟨strict, ?_⟩
  intro L hL
  choose y hy he using near L hL
  exact ⟨y,fun i => (hy i).1,fun i => (hy i).2,he⟩

end Q484.Criterion
