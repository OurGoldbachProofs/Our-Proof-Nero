import Q473Plus.Effect.PolarizedFrame
import Q473Plus.Effect.ShortDegree

namespace Q473Plus.Effect.Coleman
open Module Q473.Polar Q473Plus.Effect.RankTables CornerTransport MulOpposite
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C disc : ℕ}

theorem polarized_degree (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
    (starClosed : ∀ z ∈ L, star z ∈ L)
    (hm : 0 < m) (hcard : Nat.card Y ≤ C) (μ : ℕ → ℝ)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m)) (first : μ 1 ≤ Real.sqrt (2*m))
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
    (attained : finrank ℤ L.toAddSubgroup ≤
      finrank ℚ (shortSpan L.toAddSubgroup (μ (finrank ℤ L.toAddSubgroup))))
    {M : Type*} [AddCommGroup M] [Module L M]
    {e f : L} (he : e * e = e) (hf : f * f = f)
    (p : L →+ L →+ ℤ) (pos : ∀ x, p x x = 0 → x = 0)
    (cs : ∀ x y, |(p x y : ℝ)| ≤ ‖(x : R)‖ * ‖(y : R)‖)
    (tr : L →+ ℤ) (adj : L → L)
    (positive : ∀ x, tr (x * adj x) = 0 → x = 0)
    (bremner : ∀ D : Coordinates (1 : L) (finrank ℤ L.toAddSubgroup), ∀ x,
      (∀ y, oppositeTrace D (op (x*y)) = 0) → ∀ y, IsNilpotent (x*y))
    (nil_trace : ∀ x, IsNilpotent x → tr x = 0)
    (estimate : ∀ s, EuclideanVolumeEstimate (finrank ℤ L.toAddSubgroup) s)
    (x y : L) (a : ℕ) (ha : 0 < a) (hx : f * x * e = x) (hyx : y * x = a • e)
    (hy : e * y * f = y) (hxy : x * y = a • f)
    {n g : ℕ} (hn : n ≤ g)
    (torsion : ∀ m : ℕ, 0 < m →
      {P : M | e • P = P ∧ m • P = 0}.Finite ∧
      {P : M | e • P = P ∧ m • P = 0}.ncard ≤ m ^ (2 * n))
    (divisible : ∀ m : ℕ, 0 < m → Function.Surjective (fun P : M => m • P)) :
    ∃ z : L, f * z * e = z ∧
      (∀ Q : M, f • Q = Q → ∃ P : M, e • P = P ∧ z • P = Q) ∧
      {P : M | e • P = P ∧ z • P = 0}.Finite ∧
      {P : M | e • P = P ∧ z • P = 0}.ncard ≤ candidateBound (4*m^2) g
        (computedCatalog (shortCap m C ^ 2) (shortCap m C ^ 3)) := by
  obtain ⟨b,short,full,ind⟩ := frame_of_polarized_order L starClosed hm hcard μ
    hrank hcap unit first minima embed norm discrete point polar attained
  exact short_degree he hf p b pos full ind (fun x => ‖(x : R)‖) (fun _ => norm_nonneg _)
    cs (fun x y => norm_mul_le (x : R) (y : R)) (shortCap m C) short
    (4*m^2) hcap tr adj positive bremner nil_trace estimate
    x y a ha hx hyx hy hxy hn torsion divisible

end Q473Plus.Effect.Coleman
