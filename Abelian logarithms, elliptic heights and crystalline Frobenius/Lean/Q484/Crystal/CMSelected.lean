import Q484.Crystal.CMSpread
import Q484.Crystal.CMOpen

namespace Q484.Crystal

open Polynomial Module

/-- Only one specialization on a fibre is needed. Its index may differ
from the chosen CM index. Transport along an isomorphism over the same
j-invariant preserves the polynomial relation. -/
theorem scalar_of_selected_model {ι σ k R A : Type*} [Infinite ι] [Field k]
    [DivisionRing R] [Algebra ℚ R] [Ring A] [Algebra ℚ A]
    (K : ι → Type*) [∀ t, Field (K t)] [∀ t, Algebra ℚ (K t)]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Nontrivial (S t)] [∀ t, Algebra ℚ (S t)]
    (i : ∀ t, K t →ₐ[ℚ] S t) (hi : ∀ t, Function.Surjective (i t))
    (hk : ∀ t, finrank ℚ (K t) = 2)
    (hne : ∀ t u, t ≠ u → ¬ Nonempty (K t ≃ₐ[ℚ] K u))
    (j : ι → k) (iso : ∀ t u, j t = j u → Nonempty (S t ≃ₐ[ℚ] S u))
    (T : σ → Type*) [∀ s, Ring (T s)] [∀ s, Algebra ℚ (T s)]
    (value : σ → k)
    (transport : ∀ s t, value s = j t → Nonempty (T s ≃ₐ[ℚ] S t))
    (generic : A →ₐ[ℚ] R) (faithful : Function.Injective generic)
    (selected : ∃ f : k[X], f ≠ 0 ∧ ∀ z : k, f.eval z ≠ 0 →
      ∃ s, value s = z ∧ Nonempty (A →ₐ[ℚ] T s))
    (x : R) (a : A) (ha : generic a = x)
    (p : ℚ[X]) (hp : p.natDegree = 2) (he : aeval x p = 0) :
    ∃ q : ℚ, x = algebraMap ℚ R q := by
  obtain ⟨f,hf,hs⟩ := selected
  have hj := distinct_cm_j j K S i hi hne iso
  have hz : aeval a (minpoly ℚ x) = 0 := by
    apply faithful
    rw [← aeval_algHom_apply, ha, minpoly.aeval, map_zero]
  apply scalar_of_cm_spread K S i hi hk hne x p hp he
  refine spread_outside_finite j hj _ f hf ?_
  intro t ht
  obtain ⟨s,hsj,⟨φ⟩⟩ := hs (j t) ht
  obtain ⟨e⟩ := transport s t hsj
  let ψ := e.toAlgHom.comp φ
  exact ⟨ψ a, by rw [aeval_algHom_apply, hz, map_zero]⟩

end Q484.Crystal
