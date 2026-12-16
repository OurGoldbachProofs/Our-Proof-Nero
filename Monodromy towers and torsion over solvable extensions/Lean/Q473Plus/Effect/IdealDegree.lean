import Q473Plus.Effect.MetricDegree
import Q473Plus.Effect.IdealRanks
import Q473Plus.Effect.MetricBranch

namespace Q473Plus.Effect.RankTables

open Matrix CornerTransport MulOpposite

universe u
variable {R : Type u} [Ring R] {k r : ℕ}

theorem ideal_degree {M : Type*} [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (D : Coordinates (1 : R) k)
    (Δ : ℕ) [NeZero Δ]
    (hd : (TraceDual.gram (op ∘ basisElement D) (oppositeTrace D)).det.natAbs = Δ)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (x₀ y₀ : R) (a₀ : ℕ) (ha₀ : 0 < a₀) (hx₀ : f * x₀ * e = x₀) (hyx₀ : y₀ * x₀ = a₀ • e)
    (hy₀ : e * y₀ * f = y₀) (hxy₀ : x₀ * y₀ = a₀ • f)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ a : ℕ, 0 < a →
      {P : M | e • P = P ∧ a • P = 0}.Finite ∧
      {P : M | e • P = P ∧ a • P = 0}.ncard ≤ a ^ (2 * n))
    (divisible : ∀ a : ℕ, 0 < a → Function.Surjective (fun P : M => a • P)) :
    ∃ x : R, f * x * e = x ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ x • P = Q) ∧
      {P : M | e • P = P ∧ x • P = 0}.Finite ∧
      {P : M | e • P = P ∧ x • P = 0}.ncard ≤ ActionLists.degreeBound (blocks k (tableBound (regularCoefficients D)) Δ k) g := by
  have fx : f * x₀ = x₀ := by
    calc
      f * x₀ = f * (f * x₀ * e) := congrArg (f * ·) hx₀.symm
      _ = x₀ := by rw [← mul_assoc,← mul_assoc,hf,hx₀]
  have ey : e * y₀ = y₀ := by
    calc
      e * y₀ = e * (e * y₀ * f) := congrArg (e * ·) hy₀.symm
      _ = y₀ := by rw [← mul_assoc,← mul_assoc,he,hy₀]
  have eq := le_antisymm (ideal_rank_le D x₀ y₀ a₀ ha₀ fx hyx₀)
    (ideal_rank_le D y₀ x₀ a₀ ha₀ ey hxy₀)
  obtain ⟨hr,left⟩ := ideal_basis_rank D e
  have right := (ideal_basis_rank D f).2
  rw [← eq] at right
  exact metric_degree he hf D Δ hd estimate left right hr x₀ y₀ a₀ ha₀ hx₀ hyx₀
    hn torsion divisible

end Q473Plus.Effect.RankTables
