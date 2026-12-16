import Q473Plus.Effect.ShortBasisCatalog
import Q473Plus.Effect.RegularRadical

namespace Q473Plus.Effect.RankTables
open Matrix CornerTransport MulOpposite
variable {R : Type*} [Ring R] {k : ℕ}

theorem short_degree {M : Type*} [AddCommGroup M] [Module R M]
    {e f : R} (he : e * e = e) (hf : f * f = f)
    (p : R →+ R →+ ℤ) (b : Fin k → R)
    (pos : ∀ x, p x x = 0 → x = 0)
    (full : ∀ x, ∃ n : ℤ, n ≠ 0 ∧ ∃ c : Fin k → ℤ, n • x = ∑ i, c i • b i)
    (ind : ∀ c : Fin k → ℤ, (∑ i, c i • b i) = 0 → c = 0)
    (len : R → ℝ) (nonneg : ∀ x, 0 ≤ len x)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ len x * len y)
    (submul : ∀ x y, len (x*y) ≤ len x * len y)
    (B : ℕ) (short : ∀ i, len (b i) ≤ B)
    (rankCap : ℕ) (hs : k ≤ rankCap)
    (tr : R →+ ℤ) (adj : R → R)
    (positive : ∀ x, tr (x * adj x) = 0 → x = 0)
    (bremner : ∀ D : Coordinates (1 : R) k, ∀ x,
      (∀ y, oppositeTrace D (op (x*y)) = 0) → ∀ y, IsNilpotent (x*y))
    (nil_trace : ∀ x, IsNilpotent x → tr x = 0)
    (estimate : ∀ s, EuclideanVolumeEstimate k s)
    (x y : R) (a : ℕ) (ha : 0 < a) (hx : f * x * e = x) (hyx : y * x = a • e)
    (hy : e * y * f = y) (hxy : x * y = a • f)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ m : ℕ, 0 < m →
      {P : M | e • P = P ∧ m • P = 0}.Finite ∧
      {P : M | e • P = P ∧ m • P = 0}.ncard ≤ m ^ (2 * n))
    (divisible : ∀ m : ℕ, 0 < m → Function.Surjective (fun P : M => m • P)) :
    ∃ z : R, f * z * e = z ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ z • P = Q) ∧
      {P : M | e • P = P ∧ z • P = 0}.Finite ∧
      {P : M | e • P = P ∧ z • P = 0}.ncard ≤ candidateBound rankCap g (computedCatalog (B^2) (B^3)) := by
  obtain ⟨D,mem⟩ := short_catalog p b pos full ind len nonneg cs submul B short
  exact candidate_degree he hf D rankCap hs _ mem
    (regular_nondegenerate D tr adj positive (bremner D) nil_trace)
    estimate x y a ha hx hyx hy hxy hn torsion divisible

end Q473Plus.Effect.RankTables
