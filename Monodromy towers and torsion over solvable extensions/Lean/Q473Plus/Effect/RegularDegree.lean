import Q473Plus.Effect.RightRegular

namespace Q473Plus.Effect.RankTables

open Matrix CornerTransport MulOpposite

universe u
variable {R : Type u} [Ring R] {k r : ℕ}

theorem regular_degree {M : Type*} [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    (C : ℕ) (hC : 1 ≤ C)
    (branch : ∀ (s : ℕ) (L : Type u) [AddCommGroup L] [Module Rᵐᵒᵖ L],
      Nonempty (L ≃+ (Fin s → ℤ)) →
      Nonempty (MinimaData (op ∘ basisElement D) C s L) ∨ Nonempty (SplitData Rᵐᵒᵖ s L))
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
      {P : M | e • P = P ∧ x • P = 0}.ncard ≤ ActionLists.degreeBound (blocks k C Δ maxRank) g := by
  exact degree he hf (basisElement D) (basis_expansion D) (oppositeTrace D)
    (oppositeTrace_cyclic D) Δ hd (regularCoefficients D) (regular_multiplication D)
    (regular_trace D) C hC branch left right hr x₀ y₀ a₀ ha₀ hx₀ hyx₀ hn torsion divisible

end Q473Plus.Effect.RankTables

