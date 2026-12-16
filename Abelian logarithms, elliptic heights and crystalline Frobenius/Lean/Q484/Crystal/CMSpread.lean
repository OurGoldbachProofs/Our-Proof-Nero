import Q484.Crystal.CMReduction
import Q484.Crystal.EndMinpoly

namespace Q484.Crystal

open Polynomial Module

/-- The exceptional finite set may depend on the chosen endomorphism.
No specialization of the entire geometric generic endomorphism ring occurs. -/
theorem scalar_of_cm_spread {ι R : Type*} [Infinite ι] [DivisionRing R] [Algebra ℚ R]
    (K : ι → Type*) [∀ j, Field (K j)] [∀ j, Algebra ℚ (K j)]
    (S : ι → Type*) [∀ j, Ring (S j)] [∀ j, Nontrivial (S j)] [∀ j, Algebra ℚ (S j)]
    (i : ∀ j, K j →ₐ[ℚ] S j) (hi : ∀ j, Function.Surjective (i j))
    (hk : ∀ j, finrank ℚ (K j) = 2)
    (hne : ∀ j k, j ≠ k → ¬ Nonempty (K j ≃ₐ[ℚ] K k))
    (x : R) (p : Polynomial ℚ) (hp : p.natDegree = 2) (he : aeval x p = 0)
    (spread : ∃ bad : Set ι, bad.Finite ∧ ∀ j, j ∉ bad →
      ∃ y : S j, aeval y (minpoly ℚ x) = 0) :
    ∃ q : ℚ, x = algebraMap ℚ R q := by
  by_contra! hx
  obtain ⟨hirr, hd⟩ := end_minpoly_quadratic x p hp he hx
  obtain ⟨bad, hb, hs⟩ := spread
  obtain ⟨j,hj⟩ := hb.exists_notMem
  obtain ⟨k,hk'⟩ := (hb.insert j).exists_notMem
  obtain ⟨y,hy⟩ := hs j hj
  obtain ⟨z,hz⟩ := hs k (fun h => hk' (Set.mem_insert_of_mem _ h))
  obtain ⟨a,ha⟩ := root_in_cm_field (i j) (hi j) _ y hy
  obtain ⟨b,hl⟩ := root_in_cm_field (i k) (hi k) _ z hz
  have hne' : j ≠ k := by
    intro h
    subst k
    exact hk' (Set.mem_insert _ _)
  exact no_common_quadratic (hk j) (hk k) (hne j k hne') _ hirr hd a b ha hl

end Q484.Crystal
