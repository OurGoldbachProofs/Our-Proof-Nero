import Q484.Spectral.LatticeFluxIntegrable
import Q484.Spectral.SweepChamber

namespace Q484.Spectral
open MeasureTheory Finset Real Filter
noncomputable section
attribute [local instance] FixedPorts.positive

variable {D : Type} [MeasurableSpace D] {μ : Measure D}
  {J : Type} [Fintype J] {r : ℕ} (P : ∀ R, J → FixedPorts r R)
  (x : Fin r → ℝ × ℝ) (origin : ℝ × ℝ)
  (g : D → (ℝ × ℝ) →ₗ[ℝ] ℝ) (i : J → D → Fin r)

def meshFlux (μ : Measure D) (δ : ℝ) (R : ℕ) :=
  ∫ d, ∑ _k : Fin (R^3), ∑ e, ∑ j ∈ (P 0 e).sites.erase (i e d),
    ∑ y ∈ freeChecks R (P 0 e).sites j,
      g d (sweepSnap δ ((R:ℝ)⁻¹ • latticePoint x origin y)) *
        (log ((P 0 e).m : ℝ) / log 2) ∂μ

def meshFluxCoefficient (μ : Measure D) :=
  μ.real Set.univ * 2 * ∑ e, ((P 0 e).sites.card : ℝ) * r *
    (log ((P 0 e).m : ℝ) / log 2)

theorem meshFluxLower [IsFiniteMeasure μ]
    (hne : ∀ e, (P 0 e).sites.Nonempty)
    (a : D → D) (ha : MeasurePreserving a μ μ)
    (hanti : ∀ d v, g (a d) v = -g d v)
    (hg : ∀ v, Integrable (fun d => g d v) μ)
    (hs : ∀ e, Integrable (fun d => (P 0 e).sites.sup' (hne e) (fun j => g d (x j))) μ)
    (hi : ∀ e d, i e d ∈ (P 0 e).sites)
    (hmax : ∀ e d, ∀ j ∈ (P 0 e).sites, g d (x j) ≤ g d (x (i e d)))
    (hmeas : ∀ e, Measurable (i e))
    (hproj : ∀ d p q, g d p - g d q ≤ cartesianLength p q)
    (w : ℝ) (hw : w = ∑ e, (log ((P 0 e).m : ℝ) / log 2) *
      ∫ d, (P 0 e).sites.sup' (hne e) (fun j => g d (x j)) ∂μ)
    (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ R : ℕ in atTop, (R:ℝ)^(r+2) * (w - meshFluxCoefficient P μ * δ) ≤
      meshFlux P x origin g i μ δ R := by
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with R hr
  let bits := fun e => log ((P 0 e).m : ℝ) / log 2
  have hb (e : J) : 0 ≤ bits e := div_nonneg
    (log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (NeZero.ne (P 0 e).m)))
    (log_nonneg (by norm_num))
  have h := latticeSnapFlux x origin R hr (fun e => (P 0 e).sites) hne bits hb a ha g
    hanti hg hs i hi hmax δ hδ hproj
    (latticeFluxIntegrable x origin R (fun e => (P 0 e).sites) bits g hg i hmeas δ)
  unfold meshFluxCoefficient
  rw [hw, mul_right_comm (μ.real Set.univ * 2) _ δ]
  exact h

end
end Q484.Spectral

