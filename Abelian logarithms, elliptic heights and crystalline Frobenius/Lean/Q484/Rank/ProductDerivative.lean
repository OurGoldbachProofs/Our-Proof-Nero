import Mathlib

namespace Q484.Rank
open Module
open scoped TensorProduct

theorem product_derivative_bijective {K I ρ V W : Type*} [Field K] [Algebra ℚ K]
    [Fintype I] [Fintype ρ] [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {g : ℕ}
    (D : V ≃ₗ[ℚ] (ρ → ℚ)) (E : W →ₗ[K] (Fin g → K)) (sel : I × ρ ≃ Fin g)
    (T : (I → K ⊗[ℚ] V) ≃ₗ[K] W)
    (hT : ∀ (v : I → V) i j, E (T (fun a => (1 : K) ⊗ₜ[ℚ] v a)) (sel (i,j)) =
      algebraMap ℚ K (D (v i) j)) : Function.Bijective E := by
  classical
  let v : Fin g → I → V := fun k i => D.symm (fun j => if sel (i,j) = k then 1 else 0)
  let w : Fin g → W := fun k => T (fun a => (1 : K) ⊗ₜ[ℚ] v k a)
  have hw (k : Fin g) (i : I) (j : ρ) :
      E (w k) (sel (i,j)) = if sel (i,j) = k then 1 else 0 := by
    unfold w
    rw [hT]
    simp [v, apply_ite]
  have hs : Function.Surjective E := by
    intro y
    refine ⟨∑ k, y k • w k, ?_⟩
    funext l
    obtain ⟨⟨i,j⟩, rfl⟩ := sel.surjective l
    simp [map_sum, Finset.sum_apply, hw]
  have he : finrank K W = finrank K (Fin g → K) := by
    rw [← T.finrank_eq, finrank_pi_fintype, finrank_pi, ← Fintype.card_congr sel,
      Fintype.card_prod]
    simp [finrank_baseChange, D.finrank_eq]
  exact ⟨(LinearMap.injective_iff_surjective_of_finrank_eq_finrank he).mpr hs, hs⟩

end Q484.Rank
