import Q473Plus.Effect.OrderCorner
import Q473Plus.Effect.PullbackIntegral
import Q473Plus.Effect.PolarDet
open scoped Matrix
namespace Q473Plus.Effect.Coleman
open Module Q473.Polar
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C : ℕ} {n k : Type*} [Fintype n] [DecidableEq n] [Fintype k] [DecidableEq k]

theorem disc_of_marked_matrices (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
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
    (tr : R →+ ℝ) (trace_norm : ∀ u : R, ‖u‖^2 = tr (star u * u))
    (polar : ∀ z : L, ∀ s t : PolarPrime (primeCutoff C), point z s = point z t →
      ∃ F H : Matrix (Fin 4) (Fin 4) R, F*H = 1 ∧ H*F = 1 ∧
      (∀ i j, F i j ∈ L) ∧ (∀ i j, H i j ∈ L) ∧
      Fᴴ * pullbackMatrix z.val t * F = pullbackMatrix z.val s)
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
  refine disc_of_order_corner L starClosed hm hcard μ hrank hcap unit first last minima
    embed norm discrete point ?_ A B M S T left right orth G gram pos regular hadamard size short
  intro z s t he
  obtain ⟨F,H,fh,hf,f,h,hp⟩ := polar z s t he
  exact isometry_of_pullback_matrix L tr trace_norm z.val s t F H fh hf f h hp

end Q473Plus.Effect.Coleman
