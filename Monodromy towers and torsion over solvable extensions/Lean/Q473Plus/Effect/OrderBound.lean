import Q473Plus.Effect.Skew
import Q473Plus.Effect.GapMatch
import Q473Plus.Effect.Coleman

namespace Q473Plus.Effect.Coleman
open Module Q473.Polar
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C disc : ℕ}

theorem disc_of_polarized_order (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
    (starClosed : ∀ z ∈ L, star z ∈ L)
    (hm : 0 < m) (hcard : Nat.card Y ≤ C) (μ : ℕ → ℝ)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m)) (first : μ 1 ≤ Real.sqrt (2*m))
    (last : 0 ≤ μ (finrank ℤ L.toAddSubgroup))
    (minima : ∀ k : ℕ, 1 ≤ k → k < finrank ℤ L.toAddSubgroup → μ k < μ (k+1) →
      MinimaRanks L.toAddSubgroup k (μ k) (μ (k+1)))
    (embed : (Fin 4 → R) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (point : L → PolarPrime (primeCutoff C) → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime (primeCutoff C), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x))
    (hadamard : (disc : ℝ) ≤ (μ (finrank ℤ L.toAddSubgroup) ^ 2) ^ finrank ℤ L.toAddSubgroup) :
    disc ≤ delta m C := by
  refine disc_le_of_marked_intersections hm hcard μ hrank hcap first last minima ?_ hadamard
  intro i hi lt gap
  have hp := (marks C).choose_spec.1
  have hp' : (1 : ℝ) ≤ (primeCutoff C : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp)
  have hlt := lt_of_le_of_lt ((le_max_left _ _).trans
    (le_mul_of_one_le_left ((Real.sqrt_nonneg _).trans (le_max_right _ _)) hp')) gap
  exact marked_from_gap L.toAddSubgroup _ _ (minima i hi lt hlt) lt (1:R) L.one_mem hp
    (by rw [unit]; exact gap) (fun z => skew z.val) (skew_stable L starClosed)
    (fun z => skew_entry z.val) embed norm discrete point polar

end Q473Plus.Effect.Coleman
