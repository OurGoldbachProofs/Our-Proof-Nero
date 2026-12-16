import Mathlib

namespace Q484.Crystal

open Polynomial

theorem distinct_cm_j {ι k : Type*} (j : ι → k)
    (K : ι → Type*) [∀ t, Field (K t)] [∀ t, Algebra ℚ (K t)]
    (S : ι → Type*) [∀ t, Ring (S t)] [∀ t, Nontrivial (S t)] [∀ t, Algebra ℚ (S t)]
    (i : ∀ t, K t →ₐ[ℚ] S t) (hi : ∀ t, Function.Surjective (i t))
    (hne : ∀ t u, t ≠ u → ¬ Nonempty (K t ≃ₐ[ℚ] K u))
    (iso : ∀ t u, j t = j u → Nonempty (S t ≃ₐ[ℚ] S u)) :
    Function.Injective j := by
  intro t u h
  by_contra ne
  obtain ⟨e⟩ := iso t u h
  let f := AlgEquiv.ofBijective (i t) ⟨(i t).injective, hi t⟩
  let g := AlgEquiv.ofBijective (i u) ⟨(i u).injective, hi u⟩
  exact hne t u ne ⟨(f.trans e).trans g.symm⟩

theorem spread_outside_finite {ι k : Type*} [Field k] (j : ι → k)
    (hj : Function.Injective j) (P : ι → Prop) (f : Polynomial k) (hf : f ≠ 0)
    (h : ∀ t, f.eval (j t) ≠ 0 → P t) :
    ∃ bad : Set ι, bad.Finite ∧ ∀ t, t ∉ bad → P t := by
  classical
  refine ⟨j ⁻¹' (↑f.roots.toFinset : Set k),
    f.roots.toFinset.finite_toSet.preimage hj.injOn, ?_⟩
  intro t ht
  apply h t
  intro he
  apply ht
  exact Multiset.mem_toFinset.mpr ((mem_roots hf).mpr he)

end Q484.Crystal
