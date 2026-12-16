import Q484.Criterion.StoppedJetBasis
import Q484.Stopping.SelectedBudget

namespace Q484.Criterion
open Q484.Readout Q484.Stopping Q484.Main Q484.Scales Q484.Upper Module Filter MvPolynomial
open scoped Classical

variable {ι : Type} [Fintype ι] [DecidableEq ι] [Nonempty ι]

theorem stopped_jet_frequency {k : ℕ} {τ : ℂ} (hτ : τ ≠ 0)
    (U : Matrix ι ι ℂ) (v : ι → ℂ) (f : MvPolynomial ι ℚ) (a : ι → ℤ)
    (c : (Fin k → Letter ι) → ℚ) (scalar : ℂ) (hc : scalar ≠ 0)
    (ha : aeval (fun i => (a i : ℂ)) f ≠ 0)
    (read : ∀ x, continuousRationalFunctional ℂ c (sample k τ U x) = scalar * aeval x f)
    (D : ℕ) {p b d : ℕ} (hb : 0 < b) (hd : d = Fintype.card (Fin k → Letter ι))
    {j q : ℕ → ℕ}
    (hN : Tendsto (fun r => stageSize d (level b d r) (j r)) atTop atTop)
    (h : ∀ᶠ r in atTop, SelectedAt k τ U v p b d r (j r) (q r)) :
    let F := fun r => stageSystem k τ U v d (level b d) (cutoff b) r (j r)
    let P := fun r => primeWindowSet (window b r (j r))
    let W := fun r => equationSpace ℂ (F r)
    (∀ᶠ r in atTop, ∀ z ∈ W r, ∀ x : ι → ℂ, tensorShear k x z ∈ W r) →
    ∀ᶠ r in atTop,
      let m := sampledIndex (F r) (P r) (q r)
      let V := equationSpace ℚ (F r) ⊓ LinearMap.ker (rationalFunctional ℚ c)
      let N := m ^ k
      let e : Fin k → Letter ι := fun _ => Sum.inl ()
      (0 < N ∧ ∃ (hqN : q r ∣ N) (hdN : ∀ l : ↥(P r), l.val ∣ N),
        ∀ [NeZero N] (G : Type) [Group G]
          (B : ∀ l : ↥(P r), Submodule (ZMod l.val) (TensorWord ι k → ZMod l.val))
          (hB : ∀ l : ↥(P r), IsCompl (reducedEquationLattice l.val (F r)) (B l))
          (σ : G →* CoordinateAut (TensorWord ι k) N) (g : G)
          (z : ∀ l : ↥(P r), B l →ₗ[ZMod l.val] reducedEquationLattice l.val (F r)),
          FrequencyBudget ((samplingSubgroup e (P r) hqN hdN
            (fun l => pulledGraph (hB l) (z l))).map (σ g).toAddEquiv.toAddMonoidHom)
            ((rationalLattice V).toAddSubgroup.map (reduceIntegral N)) (degree b r (j r))) ∧
      finrank ℚ V < finrank ℚ (equationSpace ℚ (F r)) ∧
      HasJetBasis τ U f a V (Scales.count b r (j r)) m D := by
  intro F P W stable
  have hjet := stopped_jet_basis hτ U v f a c scalar hc ha read D hb hd hN h stable
  filter_upwards [hjet, selected_smaller_budget hb h] with r hr hbudget
  intro m V N e
  obtain ⟨hpos, hqN, hdN, hfreq⟩ := hbudget
  refine ⟨⟨hpos, hqN, hdN, ?_⟩, hr⟩
  intro _ G _ B hB σ g z
  exact hfreq G B hB σ g z _ hr.1

end Q484.Criterion
