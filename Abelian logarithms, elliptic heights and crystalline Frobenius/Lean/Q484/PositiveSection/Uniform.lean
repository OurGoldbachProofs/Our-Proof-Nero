import Q484.PositiveSection.Transport

namespace Q484.PositiveSection
variable {F B I V G J ι : Type*} [Field F] [Algebra F ℂ] [CommRing B] [Algebra F B]
  [Fintype ι] [Fintype I] [AddCommGroup V] [Module ℂ V] [AddCommGroup G] [Fintype J]

theorem uniform_chart_bound (z : ι → B) (e : (I → ℂ) ≃ₗ[ℂ] V) (exp : V →+ G)
    (X : J → Type*) (h : ∀ j, X j → ℂ) (s : ∀ j, X j → G) (S : (B →ₐ[F] ℂ) → G)
    (cover : ∀ φ, ∃ j x, ‖h j x‖ = ‖frame z φ‖ ∧ s j x = S φ)
    (bounds : ∀ j, ∃ N : ℕ, ∀ d ≥ N, ∃ C : ℝ, 0 ≤ C ∧
      ∀ (m : I → ℤ) (R η : ℝ), 0 ≤ R → 0 < η →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ x, η ≤ ‖h j x‖ →
        ‖character e exp m (s j x)‖ ≤ Real.exp (C * R * (η ^ d)⁻¹)) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ (m : I → ℤ) (R η : ℝ), 0 ≤ R → 0 < η →
      (∀ i, ‖(m i : ℂ)‖ ≤ R) → ∀ φ, η ≤ ‖frame z φ‖ →
        ‖character e exp m (S φ)‖ ≤ Real.exp (C * R * (η ^ d)⁻¹) := by
  classical
  choose N hN using bounds
  let d := Finset.univ.sup N
  choose C hC using fun j => hN j d (Finset.le_sup (f := N) (Finset.mem_univ j))
  refine ⟨d, ∑ j, C j, Finset.sum_nonneg (fun j _ => (hC j).1), ?_⟩
  intro m R η hR hη hm φ hφ
  obtain ⟨j, x, hx, hs⟩ := cover φ
  rw [← hs]
  refine ((hC j).2 m R η hR hη hm x (hx.symm ▸ hφ)).trans (Real.exp_le_exp.mpr ?_)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (Finset.single_le_sum (f := C) (fun i _ => (hC i).1) (Finset.mem_univ j)) hR)
    (by positivity)
end Q484.PositiveSection
