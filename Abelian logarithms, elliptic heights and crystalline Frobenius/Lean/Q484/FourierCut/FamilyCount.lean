import Q484.FourierCut.FamilyDistribution
namespace Q484.FourierCut
open Q484.Tubes Q484.Scales Filter Topology

set_option maxHeartbeats 2200000

theorem family_count {d : ℕ} (hd : 0 < d)
    (F : (Fin d → ℂ) → ℝ)
    (hloc : ∀ x, ∃ (w : (Fin d → ℂ) → ℝ) (h : (Fin d → ℂ) → ℂ),
      ContDiffAt ℝ 1 w x ∧ 0 < w x ∧ AnalyticAt ℂ h x ∧
      ∀ᶠ y in 𝓝 x, F y = w y * ‖h y‖)
    (M : (ℂ × (Fin d → ℂ)) →L[ℂ] (Fin d → ℂ))
    (hne : ∀ a : ℝ, ∃ y, F (M ((a : ℂ),complexify y)) ≠ 0)
    {m D : ℕ → ℕ} (h : PaperScale m D) {k : ℕ} (hk : 0 < k) :
    ∀ᶠ b : ℕ in atTop, ∀ᶠ j in atTop, ∀ t ∈ Set.Icc (0 : ℝ) 1,
      let N := m j ^ k
      (Finset.univ.filter (fun x : Fin d → Fin N =>
        F (M ((t : ℂ),complexify (gridPoint x))) ≤ 8 * (smoothR (m j)^b)⁻¹)).card *
          ⌊smoothR (m j)⌋₊^40 ≤ Fintype.card (Fin d → Fin N) := by
  exact family_scale h hk (f := fun t y => F (M ((t : ℂ),complexify y)))
    (family_distribution hd F hloc M hne)

end Q484.FourierCut
