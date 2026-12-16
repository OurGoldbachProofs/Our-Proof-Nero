import Q484.Crystal.CentralizerBound

namespace Q484.Crystal

open Module
open scoped TensorProduct

theorem end_dimension_le {F V : Type*} [Field F] [AddCommGroup V] [Module F V]
    (ρ : V →ₗ[F] Matrix (Fin 2) (Fin 2) F) (hρ : Function.Injective ρ)
    (A : Matrix (Fin 2) (Fin 2) F)
    (hn : ∀ t : F, A ≠ t • (1 : Matrix (Fin 2) (Fin 2) F))
    (hc : ∀ x, A * ρ x = ρ x * A) :
    finrank F V ≤ 2 := by
  let param : (F × F) →ₗ[F] Matrix (Fin 2) (Fin 2) F :=
    (LinearMap.fst F F F).smulRight 1 + (LinearMap.snd F F F).smulRight A
  have hle : LinearMap.range ρ ≤ LinearMap.range param := by
    rintro _ ⟨x,rfl⟩
    obtain ⟨s,t,h⟩ := centralizer_span_two A (ρ x) hn (hc x)
    exact ⟨(s,t),h.symm⟩
  calc
    finrank F V = finrank F (LinearMap.range ρ) :=
      (LinearEquiv.ofInjective ρ hρ).finrank_eq
    _ ≤ finrank F (LinearMap.range param) := Submodule.finrank_mono hle
    _ ≤ finrank F (F × F) := LinearMap.finrank_range_le param
    _ = 2 := by simp

theorem end_eq_quadratic {F K R : Type*} [Field F] [Algebra ℚ F]
    [Field K] [Algebra ℚ K] [Ring R] [Algebra ℚ R] [FiniteDimensional ℚ R]
    (i : K →ₐ[ℚ] R) (hk : finrank ℚ K = 2)
    (ρ : (F ⊗[ℚ] R) →ₗ[F] Matrix (Fin 2) (Fin 2) F) (hρ : Function.Injective ρ)
    (A : Matrix (Fin 2) (Fin 2) F)
    (hn : ∀ t : F, A ≠ t • (1 : Matrix (Fin 2) (Fin 2) F))
    (hc : ∀ x, A * ρ x = ρ x * A) [Nontrivial R] :
    Function.Bijective i := by
  let : FiniteDimensional ℚ K := FiniteDimensional.of_finrank_pos (by omega : 0 < finrank ℚ K)
  have he : finrank F (F ⊗[ℚ] R) = finrank ℚ R := by
    exact Module.finrank_baseChange
  have hu := end_dimension_le ρ hρ A hn hc
  have hl := LinearMap.finrank_le_finrank_of_injective (show Function.Injective i.toLinearMap from i.injective)
  have hd : finrank ℚ K = finrank ℚ R := by omega
  exact ⟨i.injective,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (f := i.toLinearMap) hd).mp
      i.injective⟩

end Q484.Crystal


