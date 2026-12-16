import Q473Plus.Effect.IntegralMinima
import Q473Plus.Effect.PolarizedDegree
import Q473Plus.Effect.PolarizedFrame
import Q473Plus.Effect.ShortDegree

namespace Q473Plus.Effect.Coleman
open Module Q473.Polar Q473Plus.Effect.RankTables CornerTransport MulOpposite
variable {R Y W : Type*} [NormedRing R] [NormedSpace ℚ R] [FiniteDimensional ℚ R]
  [StarRing R] [NormedAddCommGroup W] [InnerProductSpace ℝ W] [FiniteDimensional ℝ W]
  [Finite Y] {m C disc : ℕ}

theorem integral_degree (L : Subring R) [Module.Finite ℤ L.toAddSubgroup]
    (starClosed : ∀ z ∈ L, star z ∈ L)
    (hm : 0 < m) (hcard : Nat.card Y ≤ C)
    (hrank : 0 < finrank ℤ L.toAddSubgroup) (hcap : finrank ℤ L.toAddSubgroup ≤ 4*m^2)
    (unit : ‖(1:R)‖ = Real.sqrt (2*m))
    (integer : ∀ x ∈ L.toAddSubgroup, ∃ n : ℕ, ‖x‖^2 = n)
    (embed : (Fin 4 → R) →+ W) (norm : ∀ x, energy x = ‖embed x‖^2)
    (discrete : DiscreteTopology (embed '' (fourIntegral L.toAddSubgroup : Set (Fin 4 → R))))
    (point : L → PolarPrime (primeCutoff C) → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime (primeCutoff C), point z s = point z t →
      ∃ f : (Fin 4 → R) ≃ₗ[ℚ] (Fin 4 → R),
        (∀ x, f x ∈ fourIntegral L.toAddSubgroup ↔ x ∈ fourIntegral L.toAddSubgroup) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (skew z.val)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (skew z.val)) x))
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
  obtain ⟨μ,hμ⟩ := integral_minima L.toAddSubgroup integer
  have first : μ 1 ≤ Real.sqrt (2*m) := by
    apply (hμ 1 (by decide) hrank).2
    let S := shortSpan L.toAddSubgroup (Real.sqrt (2*m))
    have h1 : (1 : R) ∈ S := Submodule.subset_span ⟨L.one_mem,unit.le⟩
    have nz : (1 : R) ≠ 0 := by
      intro h
      rw [h,norm_zero] at unit
      have : 0 < Real.sqrt (2*(m : ℝ)) := by positivity
      exact this.ne unit
    have : Nontrivial S := ⟨⟨⟨1,h1⟩,0,fun h => nz (congrArg Subtype.val h)⟩⟩
    exact Module.finrank_pos
  refine polarized_degree L starClosed hm hcard μ hrank hcap unit first ?_
    embed norm discrete point polar (hμ _ hrank le_rfl).1 he hf p pos cs tr adj
    positive bremner nil_trace estimate x y a ha hx hyx hy hxy hn torsion divisible
  intro k hk lt gap
  exact MinimaRanks.of_closed_balls gap (hμ k hk lt.le).1
    (hμ (k+1) (Nat.succ_pos _) lt).2

end Q473Plus.Effect.Coleman
