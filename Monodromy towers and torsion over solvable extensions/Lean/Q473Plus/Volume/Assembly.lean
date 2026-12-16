import Q473Plus.Volume.Loss
import Q473Plus.Volume.SectionCost
import Q473Plus.Volume.Sheets

open Filter Topology Module

namespace Q473Plus.Volume

/-- Spaces for one pluridegree and one cover. The maps record restriction
followed by multiplication into the ample twist, and extension of the
surviving forms. No dimension or codimension estimates are fields. -/
structure Restrictions (ι : Type) (m : ℕ) where
  V : ℕ → Type
  W : ι → Type
  P : Type
  [vAdd : ∀ j, AddCommGroup (V j)]
  [vModule : ∀ j, Module ℂ (V j)]
  [vFinite : ∀ j, FiniteDimensional ℂ (V j)]
  [wAdd : ∀ v, AddCommGroup (W v)]
  [wModule : ∀ v, Module ℂ (W v)]
  [wFinite : ∀ v, FiniteDimensional ℂ (W v)]
  [pAdd : AddCommGroup P]
  [pModule : Module ℂ P]
  [pFinite : FiniteDimensional ℂ P]
  restrict : ∀ j, j < m → V j →ₗ[ℂ] (∀ v, W v)
  advance : ∀ j (hj : j < m), LinearMap.ker (restrict j hj) →ₗ[ℂ] V (j + 1)
  advance_injective : ∀ j hj, Function.Injective (advance j hj)
  extend : V m →ₗ[ℂ] P
  extend_injective : Function.Injective extend

attribute [instance] Restrictions.vAdd Restrictions.vModule Restrictions.vFinite
  Restrictions.wAdd Restrictions.wModule Restrictions.wFinite
  Restrictions.pAdd Restrictions.pModule Restrictions.pFinite

variable {ι : Type} [Fintype ι]

theorem volume_from_restrictions {r : ℕ} {m : ℕ → ℕ}
    (hm : Tendsto (fun k => (m k : ℝ)) atTop atTop)
    (data : ℕ → ∀ k, Restrictions ι (m k))
    (scale : ℕ → ℕ → ℝ) (hscale : ∀ n k, 0 ≤ scale n k)
    {base : ℝ} {canonical : ℕ → ℝ} (hb : 0 < base)
    (hs : ∀ n, Tendsto (fun k => scale n k * finrank ℂ ((data n k).V 0))
      atTop (𝓝 base))
    (ht : ∀ n, Tendsto (fun k => scale n k * finrank ℂ (data n k).P)
      atTop (𝓝 (canonical n)))
    (weight : ι → ℝ) (ratio : ℕ → ι → ℝ) (coeff : ℕ → ι → Fin r → ℝ)
    (hsparse : ∀ v, Tendsto (fun n => ratio n v) atTop (𝓝 0))
    (hilbert : ∀ n, ∀ᶠ k in atTop, ∀ v,
      scale n k * m k * finrank ℂ ((data n k).W v) =
        weight v * ratio n v +
          ∑ j : Fin r, coeff n v j * (m k : ℝ)⁻¹ ^ (j.val + 1)) :
    0 < liminf (fun n => (canonical n : EReal)) atTop := by
  refine tower_volume_positive hm hb hs ht weight ratio coeff hsparse ?_
  intro n
  filter_upwards [hilbert n] with k hk
  let D := data n k
  have h := section_cost D.V D.W (m k) D.restrict D.advance D.advance_injective
    D.extend D.extend_injective
  exact normalized_section_cost (hscale n k) h (fun v => (hk v).le)

end Q473Plus.Volume
