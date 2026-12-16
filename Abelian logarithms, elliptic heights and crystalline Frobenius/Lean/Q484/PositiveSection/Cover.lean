import Q484.PositiveSection.Compact
import Q484.PositiveSection.Growth
namespace Q484.PositiveSection
variable {I V G X J : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
    [AddCommGroup G] [TopologicalSpace X] [Fintype J]
    (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)

include ker in
theorem fixed_cover_bound (K : J → Set X) (hk : ∀ j, IsCompact (K j))
    (h : X → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) (s : X → G)
    (l p : J → I → X → ℂ)
    (hl : ∀ j i, ContinuousOn (l j i) (K j))
    (hp : ∀ j i, ContinuousOn (p j i) (K j)) (d : ℕ)
    (cover : ∀ x, h x ≠ 0 → ∃ j, x ∈ K j ∧
      exp (e (fun i => l j i x + p j i x / h x ^ d)) = s x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : I → ℤ) (R η : ℝ), 0 ≤ R → 0 < η →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ x, η ≤ ‖h x‖ →
        ‖character e exp m (s x)‖ ≤ Real.exp (C * R * (η ^ d)⁻¹) := by
  obtain ⟨C, hc, hb⟩ := pole_bounds K hk h hh l p hl hp d
  refine ⟨‖(2 * Real.pi * Complex.I : ℂ)‖ * Fintype.card I * C, by positivity, ?_⟩
  intro m R η hR hη hm x hx
  have hn := norm_pos_iff.mp (hη.trans_le hx)
  obtain ⟨j, hj, he⟩ := cover x hn
  exact character_bound e exp ker m hR hc hη hm hx _ he (fun i => hb j i x hj hn)
end Q484.PositiveSection
