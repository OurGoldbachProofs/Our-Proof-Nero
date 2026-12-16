import Q484.Crystal.CMBranches
import Q484.Crystal.CMIntegral

namespace Q484.Crystal

open Polynomial Module

/-- The cover can be the integral closure in the full algebraic closure.
The open set and ring of relative endomorphisms vary with the element.
No scalarity, surjectivity on CM endomorphisms, or genericity of j is
assumed in algebraic form. -/
theorem branches_from_relative_endomorphisms {ι k R T U B Γ : Type*}
    [Infinite ι] [Field k] [IsAlgClosed k] [DivisionRing R] [Algebra ℚ R]
    [Ring T] [Algebra ℚ T] [CommRing B] [IsDomain B] [Algebra k B]
    [LinearOrderedCommGroupWithZero Γ]
    (K : ι → Type*) [∀ t, Field (K t)] [∀ t, Algebra ℚ (K t)]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Nontrivial (S t)] [∀ t, Algebra ℚ (S t)]
    (i : ∀ t, K t →ₐ[ℚ] S t)
    (hk : ∀ t, finrank ℚ (K t) = 2)
    (hne : ∀ t u, t ≠ u → ¬ Nonempty (K t ≃ₐ[ℚ] K u))
    (v w : ∀ t, Valuation (K t) Γ)
    (same : ∀ t q, v t (algebraMap ℚ (K t) q) = w t (algebraMap ℚ (K t) q))
    (π : ∀ t, K t) (sep : ∀ t, v t (π t) ≠ w t (π t))
    (descent : ∀ t, ∀ y : S t, ∃ m : ℕ, 0 < m ∧ Commute (i t (π t) ^ m) y)
    (specialQuad : ∀ t, ∀ y : S t, ∃ a b : ℚ,
      y ^ 2 = algebraMap ℚ (S t) a * y + algebraMap ℚ (S t) b)
    (j : ι → k) (iso : ∀ t u, j t = j u → Nonempty (S t ≃ₐ[ℚ] S u))
    (quad : ∀ x : R, ∃ p : Polynomial ℚ, p.natDegree = 2 ∧ aeval x p = 0)
    (base : Polynomial k →ₐ[k] B) (hb : Function.Injective base)
    (hint : base.toRingHom.IsIntegral)
    (A : R → Type*) [∀ x, Ring (A x)] [∀ x, Algebra ℚ (A x)]
    (generic : ∀ x, A x →ₐ[ℚ] R) (faithful : ∀ x, Function.Injective (generic x))
    (relative : ∀ x, ∃ a : A x, generic x a = x)
    (fibre : ∀ x, ∃ u : B, u ≠ 0 ∧ ∀ t, ∀ y : B →ₐ[k] k,
      y (base X) = j t → y u ≠ 0 → Nonempty (A x →ₐ[ℚ] S t))
    (specializes : R → T → Prop)
    (scalar : ∀ q : ℚ, ∀ y : T, specializes (algebraMap ℚ R q) y → y = algebraMap ℚ T q)
    (α : T) (hα : ∀ q : ℚ, α ≠ algebraMap ℚ T q)
    (m : ℚ) (l r : U)
    (lift : l = r → ∃ x : R, specializes x (α + algebraMap ℚ T m)) : l ≠ r := by
  have hi : ∀ t, Function.Surjective (i t) := fun t =>
    cm_reduction_surjective (i t) (v t) (w t) (same t) (π t) (sep t)
      (descent t) (specialQuad t)
  intro e
  obtain ⟨x,hx⟩ := lift e
  obtain ⟨u,hu,hf⟩ := fibre x
  obtain ⟨a,ha⟩ := relative x
  obtain ⟨f,hf0,hs⟩ := spread_single_endomorphism S j base hb hint u hu (generic x)
    (faithful x) hf x a ha
  obtain ⟨p,hp,he⟩ := quad x
  have hj := distinct_cm_j j K S i hi hne iso
  obtain ⟨q,hq⟩ := scalar_of_cm_spread K S i hi hk hne x p hp he
    (spread_outside_finite j hj _ f hf0 hs)
  rw [hq] at hx
  have hh := scalar q _ hx
  apply hα (q - m)
  rw [map_sub, ← hh, add_sub_cancel_right]

end Q484.Crystal
