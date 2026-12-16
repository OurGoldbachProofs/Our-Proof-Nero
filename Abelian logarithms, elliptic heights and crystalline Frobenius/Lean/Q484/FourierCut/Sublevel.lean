import Q484.FourierCut.PoleGenerators
import Q484.FourierCut.SiteGeometry

namespace Q484.FourierCut
open Metric
variable {d : ℕ} {σ : Type*} [Fintype σ]

def sublevelPole (h : (Fin d → ℂ) → ℂ) (η : ℝ) (_ : Fin 1) : Set (Fin d → ℝ) :=
  {x | ‖h (fun j => (x j : ℂ))‖ < η}

def complexCube (d : ℕ) : Set (Fin d → ℂ) :=
  (fun (x : Fin d → ℝ) j => (x j : ℂ)) '' Set.Icc 0 1

theorem cube_compact : IsCompact (complexCube d) :=
  isCompact_Icc.image (by fun_prop)

theorem sublevel_generators {δ : ℝ} (hδ : 0 < δ)
    (a : ℕ) (f g : (Fin d → ℂ) → σ → ℂ) (h : (Fin d → ℂ) → ℂ)
    (hh : AnalyticOnNhd ℂ h (cthickening δ (complexCube d)))
    (hg : ∀ i, AnalyticOnNhd ℂ (fun y => g y i) (cthickening δ (complexCube d)))
    (he : ∀ y ∈ cthickening δ (complexCube d), h y ≠ 0 → ∀ i, f y i = g y i / h y ^ a) :
    ∃ (C : ℝ) (b : ℕ), 1 ≤ C ∧ C ≤ 2 ^ b ∧
      ∀ (ε η : ℝ), 0 < ε → 0 < η → η ≤ 1 →
      0 < η / (2 * C) ∧ 1 ≤ C * (η ^ a)⁻¹ ∧
      generatorBalls f (siteDomain ε (sublevelPole h η)) η (η / (2 * C)) (C * (η ^ a)⁻¹) ∧
      ∀ m : ℕ, η⁻¹ ≤ 2 ^ m →
        C * (η ^ a)⁻¹ ≤ (2 : ℝ) ^ (b + m * a) ∧
        generatorBalls f (siteDomain ε (sublevelPole h η)) η (η / (2 * C))
          ((2 : ℝ) ^ (b + m * a)) := by
  obtain ⟨C, b, hc, hb, hu⟩ := poleGenerators cube_compact hδ a f g h hh hg he
  refine ⟨C, b, hc, hb, ?_⟩
  intro ε η hε hp hη
  apply hu _ η hp hη
  intro x hx
  have hm : x ∈ siteDomain ε (sublevelPole h η) := by
    by_contra ho
    rw [infDist_zero_of_mem (show x ∈ (siteDomain ε (sublevelPole h η))ᶜ from ho)] at hx
    exact (hp.trans hx).false
  exact ⟨⟨x, ⟨fun l => hε.le.trans (hm.1 l).1,
    fun l => (hm.1 l).2.trans (sub_le_self _ hε.le)⟩, rfl⟩, le_of_not_gt (hm.2 0)⟩

end Q484.FourierCut

