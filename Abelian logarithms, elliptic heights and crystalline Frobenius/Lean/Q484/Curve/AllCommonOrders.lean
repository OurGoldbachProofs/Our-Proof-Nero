import Q484.Curve.CliffordOrder

namespace Q484.Curve
open Module MvPolynomial
open scoped Classical

variable {k K σ ρ ι : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

theorem fixed_finrank_le_generic (M : Matrix ρ ι (MvPolynomial σ k))
    {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M t)), columnsAt M y) :
    finrank k V ≤ finrank K (columnsAt M t) := by
  have test (r : ℕ) : finrank K (columnsAt M t) ≤ r ↔
      ∀ y : σ → k, finrank k (columnsAt M y) ≤ r := by
    have h := generic_rank_test M ht r
    simp only [Matrix.rank_eq_finrank_span_cols] at h
    exact h
  have upper := (test _).mp le_rfl
  have ex : ∃ y : σ → k, finrank k (columnsAt M y) = finrank K (columnsAt M t) := by
    by_contra! ne
    have pos := lt_of_le_of_ne (upper 0) (ne 0)
    have h := (test (finrank K (columnsAt M t) - 1)).mpr
      (fun y => Nat.le_sub_one_of_lt (lt_of_le_of_ne (upper y) (ne y)))
    omega
  obtain ⟨y,hy⟩ := ex
  have sub : V ≤ columnsAt M y := by
    rw [fixedSpace]
    exact iInf_le_of_le y (iInf_le _ hy)
  exact (Submodule.finrank_mono sub).trans hy.le

/-- The set of algebraic common zeros may be infinite. Only its
intersection with the support of the common divisor contributes. -/
theorem all_common_orders {X : Type*} (M : Matrix ρ ι (MvPolynomial σ k))
    {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M t)), columnsAt M y)
    (points : Set X) (support : Finset X) (c : X → ℕ → ρ → k) (multiplicity : X → ℕ)
    (constant : ∀ x ∈ points, c x 0 = 0)
    (outside : ∀ x ∉ support, multiplicity x = 0)
    (U F G : Submodule k (PowerSeries k))
    [FiniteDimensional k U] [FiniteDimensional k F] [FiniteDimensional k G]
    (small : finrank K (columnsAt M t) < Fintype.card ρ)
    (inc : U ≤ G) (mul : ∀ u ∈ U, ∀ f ∈ F, u*f ∈ G)
    (rr : finrank k F + finrank k G = (∑ x ∈ support, multiplicity x) + 1 + finrank k U)
    (pull : Module.Dual k ((ρ → k) ⧸ V) →ₗ[k] U) (inj : Function.Injective pull)
    (jet : X → U →ₗ[k] PowerSeries k)
    (deriv : ∀ x ∈ points, ∀ l n, PowerSeries.coeff n (jet x (pull l)) =
      l (V.mkQ (differentialCoeffs (c x) n)))
    (vanish : ∀ x ∈ points, ∀ i < multiplicity x, ∀ l,
      PowerSeries.coeff i (jet x (pull l)) = 0)
    (attain : ∀ x ∈ points, ∃ l, PowerSeries.coeff (multiplicity x) (jet x (pull l)) ≠ 0) :
    (∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
      (fun n i => algebraMap k K (c x n i))) (multiplicity x + 1)) ∧
    (∀ x ∈ points, x ∉ support → ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
      (fun n i => algebraMap k K (c x n i))) 1) ∧
    (∑' x : points, ((multiplicity x.val + 1) - 1)) =
      (∑ x ∈ support.filter (· ∈ points), ((multiplicity x + 1) - 1)) ∧
    (∑' x : points, ((multiplicity x.val + 1) - 1)) ≤
      2 * finrank k G - 2 * (finrank k (ρ → k) - finrank k V) ∧
    (finrank k G = finrank k (ρ → k) → V = ⊥ → ∀ x ∈ points,
      ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
        (fun n i => algebraMap k K (c x n i))) 1) := by
  have proper : finrank k V < finrank k (ρ → k) := by
    rw [Module.finrank_pi]
    exact (fixed_finrank_le_generic M ht V fixedSpace).trans_lt small
  have finiteOrders (s : Finset X) (hs : ∀ x ∈ s, x ∈ points) :=
    orders_of_section_expansions M ht V fixedSpace s support c multiplicity
      (fun x hx => constant x (hs x hx)) outside U F G proper inc mul rr pull inj jet
      (fun x hx => deriv x (hs x hx)) (fun x hx => vanish x (hs x hx))
      (fun x hx => attain x (hs x hx))
  have single (x : X) (hx : x ∈ points) := finiteOrders {x} (by simpa using hx)
  have each (x : X) (hx : x ∈ points) := (single x hx).1 x (Finset.mem_singleton_self _)
  have total : (∑' x : points, ((multiplicity x.val + 1) - 1)) =
      (∑ x ∈ support.filter (· ∈ points), ((multiplicity x + 1) - 1)) := by
    let f := fun x => (multiplicity x + 1) - 1
    change (∑' x : points, f x.val) = _
    rw [tsum_subtype]
    refine (tsum_eq_sum (s := support.filter (· ∈ points)) ?_).trans ?_
    · intro x hx
      by_cases hp : x ∈ points
      · rw [Set.indicator_of_mem hp]
        have hn : x ∉ support := fun h => hx (Finset.mem_filter.mpr ⟨h,hp⟩)
        simp [f, outside x hn]
      · exact Set.indicator_of_notMem hp _
    · exact Finset.sum_congr rfl fun x hx =>
        Set.indicator_of_mem (Finset.mem_filter.mp hx).2 f
  refine ⟨each, ?_, total, ?_, ?_⟩
  · intro x hx hn
    simpa only [outside x hn, Nat.zero_add] using each x hx
  · rw [total]
    exact (finiteOrders (support.filter (· ∈ points))
      (fun _ hx => (Finset.mem_filter.mp hx).2)).2.1
  · intro hg hv x hx
    exact (single x hx).2.2 hg hv x (Finset.mem_singleton_self _)

end Q484.Curve
