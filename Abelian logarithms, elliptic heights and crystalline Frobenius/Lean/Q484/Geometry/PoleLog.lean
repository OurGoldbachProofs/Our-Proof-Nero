import Q484.PositiveSection.Cover

namespace Q484.Geometry
open Q484.PositiveSection

variable {I V G X J : Type*} [Fintype I] [AddCommGroup V] [Module ℂ V]
  [AddCommGroup G] [TopologicalSpace X] [Fintype J] {n : ℕ}

/-- A vector-kernel correction with a pole of order at most d contributes
the same pole order to the logarithmic coordinates of the section. -/
theorem pole_log_bound (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (ker : ∀ z : I → ℂ, exp (e z) = 0 ↔ ∀ i, ∃ a : ℤ, z i = a)
    (K : J → Set X) (hk : ∀ j, IsCompact (K j))
    (h : X → ℂ) (hh : ∀ x, ‖h x‖ ≤ 1) (s : X → G)
    (l : J → X → I → ℂ) (q : J → X → Fin n → ℂ)
    (hl : ∀ j, ContinuousOn (l j) (K j)) (hq : ∀ j, ContinuousOn (q j) (K j))
    (u : (Fin n → ℂ) →ₗ[ℂ] (I → ℂ)) (k : (Fin n → ℂ) →+ G)
    (hu : ∀ v, exp (e (u v)) = k v) (d : ℕ)
    (cover : ∀ x, h x ≠ 0 → ∃ j, x ∈ K j ∧
      s x = exp (e (l j x)) + k ((h x ^ d)⁻¹ • q j x)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (m : I → ℤ) (R η : ℝ), 0 ≤ R → 0 < η →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ x, η ≤ ‖h x‖ →
        ‖character e exp m (s x)‖ ≤ Real.exp (C * R * (η ^ d)⁻¹) := by
  refine fixed_cover_bound e exp ker K hk h hh s (fun j i x => l j x i)
    (fun j i x => u (q j x) i) ?_ ?_ d ?_
  · exact fun j i => (continuous_apply i).comp_continuousOn (hl j)
  · exact fun j i => ((continuous_apply i).comp u.continuous_of_finiteDimensional).comp_continuousOn
      (hq j)
  · intro x hx
    obtain ⟨j, hj, hs⟩ := cover x hx
    refine ⟨j, hj, ?_⟩
    have he : (fun i => l j x i + u (q j x) i / h x ^ d) =
        l j x + u ((h x ^ d)⁻¹ • q j x) := by
      funext i
      rw [map_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul, div_eq_mul_inv, mul_comm]
    rw [he, map_add, map_add, hu, hs]

end Q484.Geometry
