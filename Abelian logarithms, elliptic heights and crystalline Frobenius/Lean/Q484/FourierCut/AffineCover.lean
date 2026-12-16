import Q484.FourierCut.FiniteCover
import Q484.FourierCut.AffinePole

open CategoryTheory AlgebraicGeometry
namespace Q484.FourierCut
open Metric

set_option maxHeartbeats 1800000

theorem affine_cover_generators {d p : ℕ} {σ : Type} [Fintype σ]
    (K : Fin p → Set (Fin d → ℂ)) (hk : ∀ i, IsCompact (K i))
    (hcover : complexCube d ⊆ ⋃ i, K i)
    (δ : Fin p → ℝ) (hδ : ∀ i, 0 < δ i)
    (X : Fin p → Scheme) [∀ i, IsAffine (X i)]
    (h : ∀ i, Γ(X i, ⊤)) (t : ∀ i, σ → Γ((X i).basicOpen (h i), ⊤))
    (ev : ∀ i, (Fin d → ℂ) → Γ(X i, ⊤) →+* ℂ)
    (ha : ∀ i, ∀ s : Γ(X i, ⊤),
      AnalyticOnNhd ℂ (fun y => ev i y s) (cthickening (δ i) (K i)))
    (f : (Fin d → ℂ) → σ → ℂ)
    (he : ∀ i, ∀ y ∈ cthickening (δ i) (K i), ev i y (h i) ≠ 0 →
      ∃ v : Γ((X i).basicOpen (h i), ⊤) →+* ℂ,
        (∀ s, v (((X i).basicOpen (h i)).ι.appTop s) = ev i y s) ∧
          ∀ j, f y j = v (t i j)) :
    ∃ (C : ℝ) (A : ℕ), 1 ≤ C ∧ ∀ (ε margin : ℝ), 0 < ε → 0 < margin → margin ≤ 1 →
      0 < margin / (2 * C) ∧ 1 ≤ C * (margin ^ A)⁻¹ ∧
      generatorBalls f (siteDomain ε (localPole K (fun i y => ev i y (h i)) margin))
        margin (margin / (2 * C)) (C * (margin ^ A)⁻¹) := by
  choose a g hg hf using fun i => affinePoleOn (h i) (t i) (ev i) (ha i) f (he i)
  exact finite_generators K hk hcover δ hδ a f g (fun i y => ev i y (h i))
    (fun i => ha i (h i)) hg hf

end Q484.FourierCut
