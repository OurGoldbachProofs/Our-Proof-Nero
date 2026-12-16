import Q473Plus.Effect.RegularDegree
import Q473Plus.Effect.MetricBranch

namespace Q473Plus.Effect.RankTables

open Matrix CornerTransport MulOpposite

universe u
variable {R : Type u} [Ring R] {k r : ℕ}

theorem metric_degree {M : Type*} [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (left : Nonempty (ideal e ≃+ (Fin r → ℤ)))
    (right : Nonempty (ideal f ≃+ (Fin r → ℤ)))
    {maxRank : ℕ} (hr : r ≤ maxRank)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ a : ℕ, 0 < a →
      {P : M | e • P = P ∧ a • P = 0}.Finite ∧
      {P : M | e • P = P ∧ a • P = 0}.ncard ≤ a ^ (2 * n))
    (divisible : ∀ a : ℕ, 0 < a → Function.Surjective (fun P : M => a • P)) :
    ∃ x : R, f * x * e = x ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ x • P = Q) ∧
      {P : M | e • P = P ∧ x • P = 0}.Finite ∧
      {P : M | e • P = P ∧ x • P = 0}.ncard ≤ ActionLists.degreeBound (blocks k (tableBound (regularCoefficients D)) Δ maxRank) g := by
  refine regular_degree he hf D Δ hd (tableBound (regularCoefficients D))
    (by unfold tableBound; omega) ?_ left right hr x₀ y₀ a₀ ha₀ hx₀ hyx₀ hn torsion divisible
  intro s L _ _ hL
  obtain ⟨E⟩ := hL
  refine metric_branch (op ∘ basisElement D) ?_ (regularCoefficients D) ?_ (estimate s) E
  · intro z
    obtain ⟨v, hv⟩ := basis_expansion D z.unop
    refine ⟨v, unop_injective ?_⟩
    simpa [Function.comp_def, -zsmul_eq_mul] using hv
  · intro j i
    apply unop_injective
    simpa [Function.comp_def, -zsmul_eq_mul] using regular_multiplication D j i

end Q473Plus.Effect.RankTables
