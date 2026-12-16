import Mathlib

namespace Q484.Crystal

/-- An infinite family of invariant cyclic subgroups detects
commutators when every nonzero operator has finite kernel. -/
theorem ordinary_comm {R E : Type*} [Ring R] [AddCommGroup E] [Module R E]
    (t : ℕ → E) (ht : Function.Injective t)
    (preserve : ∀ r : R, ∀ n, ∃ k : ℤ, r • t n = k • t n)
    (finite : ∀ r : R, r ≠ 0 → Set.Finite {x : E | r • x = 0}) :
    ∀ x y : R, x * y = y * x := by
  intro x y
  by_contra h
  apply (Set.infinite_range_of_injective ht)
  refine (finite (x * y - y * x) (sub_ne_zero.mpr h)).subset ?_
  rintro _ ⟨n, rfl⟩
  obtain ⟨a, ha⟩ := preserve x n
  obtain ⟨b, hb⟩ := preserve y n
  change (x * y - y * x) • t n = 0
  rw [sub_smul, mul_smul, mul_smul, hb, ha, smul_comm x b, smul_comm y a,
    ha, hb, smul_comm a b, sub_self]

end Q484.Crystal
