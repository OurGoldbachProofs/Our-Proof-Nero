import Mathlib
namespace Q473Plus
open scoped BigOperators
open IsGalois
variable {K L F : Type*} [Field K] [Field L] [Algebra K L]
  [FiniteDimensional K L] [IsGalois K L] [Group F]

theorem regular_frame (ρ : (L ≃ₐ[K] L) →* F) :
    ∃ v : F → L, (∀ γ x, v (ρ γ * x) = γ (v x)) ∧
      ∀ u : F, (∀ x, v (x * u) = v x) → u = 1 := by
  classical
  let B := IsGalois.normalBasis K L
  let v (x : F) := ∑ σ : L ≃ₐ[K] L, if ρ σ = x then B σ else 0
  refine ⟨v, ?_, ?_⟩
  · intro γ x
    unfold v
    rw [map_sum]
    symm
    apply Fintype.sum_equiv (Equiv.mulLeft γ)
    intro σ
    change γ (if ρ σ = x then B σ else 0) = if ρ (γ * σ) = ρ γ * x then B (γ * σ) else 0
    simp only [map_mul, mul_right_inj, apply_ite γ, map_zero]
    split
    · change γ (IsGalois.normalBasis K L σ) = IsGalois.normalBasis K L (γ * σ)
      rw [IsGalois.normalBasis_apply σ, IsGalois.normalBasis_apply (γ * σ)]
      rfl
    · rfl
  · intro u h
    have he : v u = v 1 := by simpa using h 1
    have coeff (x : F) : B.repr (v x) 1 = if 1 = x then 1 else 0 := by
      unfold v
      change (B.coord 1) _ = _
      rw [map_sum]
      rw [Finset.sum_eq_single (1 : L ≃ₐ[K] L)]
      · simp [Module.Basis.coord_apply, apply_ite]
      · intro σ _ hs
        split <;> simp [Module.Basis.coord_apply, Ne.symm hs]
      · simp
    by_contra hn
    have := congrArg (fun z => B.repr z 1) he
    simp [coeff, Ne.symm hn] at this

end Q473Plus


