import Mathlib

namespace Q484.Crystal

/- §7, full-lift-lemma. Work in the residue field. The trace and degree
   identities for the two tangent maps are the geometric inputs. -/
theorem lift_degree_exception {k : Type*} [Field k] (tr deg : k)
    (h : ∀ m : ℤ, (m : k)^2 + tr * (m : k) + deg = 0) :
    (2 : k) = 0 ∧ deg = 0 ∧ tr = 1 := by
  have hd : deg = 0 := by simpa using h 0
  have hp := h 1
  have hn := h (-1)
  simp only [Int.cast_neg, Int.cast_one, hd, add_zero] at hp hn
  refine ⟨?_, hd, ?_⟩
  · linear_combination hp + hn
  · linear_combination -hn

theorem lift_degree_shift {k : Type*} [Field k] (tr deg : k)
    (h : (2 : k) ≠ 0 ∨ deg ≠ 0 ∨ tr ≠ 1) :
    ∃ m : ℤ, (m : k)^2 + tr * (m : k) + deg ≠ 0 := by
  by_contra! hall
  obtain ⟨htwo, hd, ht⟩ := lift_degree_exception tr deg hall
  rcases h with h | h | h
  · exact h htwo
  · exact h hd
  · exact h ht

theorem lift_tangent_choice {k : Type*} [Field k] (tr deg x y : k)
    (hs : x + y = tr) (hd : x * y = deg) :
    ∃ m : ℤ, (m : k)^2 + tr * (m : k) + deg ≠ 0 ∨
      ((2 : k) = 0 ∧ (m = 0 ∨ m = 1) ∧ x + (m : k) = 0 ∧ y + (m : k) = 1) := by
  by_cases h : ∀ m : ℤ, (m : k)^2 + tr * (m : k) + deg = 0
  · obtain ⟨htwo, hdeg, ht⟩ := lift_degree_exception tr deg h
    have hsum := hs.trans ht
    rcases mul_eq_zero.mp (hd.trans hdeg) with hx | hy
    · refine ⟨0, Or.inr ⟨htwo, Or.inl rfl, by simp [hx], ?_⟩⟩
      simpa [hx] using hsum
    · have hx : x = 1 := by simpa [hy] using hsum
      refine ⟨1, Or.inr ⟨htwo, Or.inr rfl, ?_, by simp [hy]⟩⟩
      rw [Int.cast_one, hx, one_add_one_eq_two]
      exact htwo
  · obtain ⟨m, hm⟩ := not_forall.mp h
    exact ⟨m, Or.inl hm⟩

/- The correction of the ordered level basis is a right action. -/
theorem lift_level_correction {G X : Type*} [Group G] (act : X → G → X)
    (assoc : ∀ x g h, act (act x g) h = act x (g * h))
    (unit : ∀ x, act x 1 = x) (f : X → X) (i : X) (C : G)
    (equiv : ∀ x g, f (act x g) = act (f x) g) (hi : f i = act i C) :
    f (act i C⁻¹) = i := by
  rw [equiv, hi, assoc, mul_inv_cancel, unit]

theorem lift_level_rigidity_bound (ℓ : ℕ) (hl : 5 ≤ ℓ) :
    4 < ℓ ^ 2 := by
  nlinarith

theorem lift_subtract_integer {R S : Type*} [Ring R] [Ring S]
    (sp : R →+* S) (β : R) (α : S) (m : ℤ)
    (h : sp β = α + (m : S)) :
    sp (β - (m : R)) = α := by
  rw [map_sub, map_intCast, h, add_sub_cancel_right]

end Q484.Crystal
