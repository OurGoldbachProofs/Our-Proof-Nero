import Q484.Crystal.CMSpread
import Q484.Crystal.CMOpen
import Q484.Crystal.ModularFixed

namespace Q484.Crystal

open Polynomial Module

/-- A generic lifted endomorphism is tested only against the open set on
which its own equation spreads. Its specialization at the chosen branch
would be the translate of a given nonscalar endomorphism. -/
theorem distinct_branches_of_cm_open {ι k R T U : Type*} [Infinite ι] [Field k]
    [DivisionRing R] [Algebra ℚ R] [Ring T] [Algebra ℚ T]
    (K : ι → Type*) [∀ t, Field (K t)] [∀ t, Algebra ℚ (K t)]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Nontrivial (S t)] [∀ t, Algebra ℚ (S t)]
    (i : ∀ t, K t →ₐ[ℚ] S t) (hi : ∀ t, Function.Surjective (i t))
    (hk : ∀ t, finrank ℚ (K t) = 2)
    (hne : ∀ t u, t ≠ u → ¬ Nonempty (K t ≃ₐ[ℚ] K u))
    (j : ι → k) (iso : ∀ t u, j t = j u → Nonempty (S t ≃ₐ[ℚ] S u))
    (quad : ∀ x : R, ∃ p : Polynomial ℚ, p.natDegree = 2 ∧ aeval x p = 0)
    (spread : ∀ x : R, ∃ f : Polynomial k, f ≠ 0 ∧ ∀ t, f.eval (j t) ≠ 0 →
      ∃ y : S t, aeval y (minpoly ℚ x) = 0)
    (specialize : R →ₐ[ℚ] T) (α : T) (hα : ∀ q : ℚ, α ≠ algebraMap ℚ T q)
    (m : ℚ) (l r : U)
    (lift : l = r → ∃ x : R, specialize x = α + algebraMap ℚ T m) : l ≠ r := by
  intro e
  obtain ⟨x,hx⟩ := lift e
  obtain ⟨p,hp,he⟩ := quad x
  obtain ⟨f,hf,hs⟩ := spread x
  have hj := distinct_cm_j j K S i hi hne iso
  obtain ⟨q,hq⟩ := scalar_of_cm_spread K S i hi hk hne x p hp he
    (spread_outside_finite j hj _ f hf hs)
  rw [hq, specialize.commutes] at hx
  apply hα (q - m)
  rw [map_sub, hx, add_sub_cancel_right]

end Q484.Crystal
