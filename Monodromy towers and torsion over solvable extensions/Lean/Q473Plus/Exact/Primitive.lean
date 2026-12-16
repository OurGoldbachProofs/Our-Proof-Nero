import Mathlib

namespace Q473Plus.Exact

variable {R M I J S : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {p : ℕ} [Fact p.Prime]

/-- A coordinate primitive in each projection determines the exponents of a
jointly scaled lattice, even when the lattice does not split. -/
theorem primitiveDepth
    (D : (I → ℤ) → M →ₗ[R] M) (F : S → Submodule R M)
    (coord : I → J → M → ℚ_[p])
    (diag : ∀ a i j x, coord i j (D a x) = (p : ℚ_[p]) ^ (a i) * coord i j x)
    (integral : ∀ s x, x ∈ F s → ∀ i j, ‖coord i j x‖ ≤ 1)
    (primitive : ∀ s i, ∃ x ∈ F s, ∃ j, ‖coord i j x‖ = 1) :
    ∃ depth : Submodule R M → I → ℤ, ∀ s a, depth ((F s).map (D a)) = a := by
  classical
  have oneWay (s t : S) (a b : I → ℤ)
      (sub : (F s).map (D a) ≤ (F t).map (D b)) (i : I) : b i ≤ a i := by
    obtain ⟨x,hx,j,hj⟩ := primitive s i
    obtain ⟨y,hy,he⟩ := sub (show D a x ∈ (F s).map (D a) from ⟨x,hx,rfl⟩)
    have hpos : 0 < ‖(p : ℚ_[p])‖ := norm_pos_iff.mpr (by
      exact_mod_cast (Fact.out : p.Prime).ne_zero)
    apply (zpow_right_strictAnti₀ hpos Padic.norm_p_lt_one).le_iff_ge.mp
    calc
      ‖(p : ℚ_[p])‖ ^ (a i) = ‖coord i j (D a x)‖ := by
        rw [diag,norm_mul,norm_zpow,hj,mul_one]
      _ = ‖coord i j (D b y)‖ := by rw [he]
      _ ≤ ‖(p : ℚ_[p])‖ ^ (b i) := by
        rw [diag,norm_mul,norm_zpow]
        exact mul_le_of_le_one_right (by positivity) (integral t y hy i j)
  have existsDepth (L : Submodule R M) :
      ∃ a : I → ℤ, ∀ s b, L = (F s).map (D b) → a = b := by
    by_cases h : ∃ s a, L = (F s).map (D a)
    · obtain ⟨s,a,rfl⟩ := h
      refine ⟨a,fun t b he => funext fun i => ?_⟩
      exact le_antisymm (oneWay t s b a he.ge i) (oneWay s t a b he.le i)
    · exact ⟨0,fun s b he => (h ⟨s,b,he⟩).elim⟩
  choose depth hd using existsDepth
  exact ⟨depth,fun s a => hd _ s a rfl⟩

end Q473Plus.Exact
