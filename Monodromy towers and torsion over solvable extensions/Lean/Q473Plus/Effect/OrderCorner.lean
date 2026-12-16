import Q473Plus.Effect.Gram
import Q473Plus.Effect.OrderBound
namespace Q473Plus.Effect.Coleman
open Module Q473.Polar
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C : ℕ} {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

theorem disc_of_order_corner (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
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
    (A : Matrix n n ℤ) (B : Matrix k k ℤ)
    (M S T : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (left : ∀ i j, M (.inl i) (.inl j) = A i j)
    (right : ∀ i j, M (.inr i) (.inr j) = B i j)
    (orth : ∀ i j, M (.inr i) (.inl j) = 0)
    (G : Matrix (n ⊕ k) (n ⊕ k) ℤ)
    (gram : G = (S * T).transpose * M * T)
    (pos : G.PosDef) (regular : G.det ≠ 0)
    (hadamard : Hadamard (n ⊕ k))
    (size : Fintype.card (n ⊕ k) = finrank ℤ L.toAddSubgroup)
    (short : ∀ i, (G i i : ℝ) ∈ Set.Icc 0 (μ (finrank ℤ L.toAddSubgroup) ^ 2)) :
    A.det.natAbs ≤ delta m C := by
  have h := corner_le_of_short_diagonal A B M S T left right orth G gram pos regular short hadamard
  rw [size] at h
  exact disc_of_polarized_order L starClosed hm hcard μ hrank hcap unit first last minima
    embed norm discrete point polar h

end Q473Plus.Effect.Coleman
