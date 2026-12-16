import Q484.Curve.JetOrder

namespace Q484.Curve
open Cardinal Module
universe u
variable {ι β F : Type*} {K L : Type u} [Field F] [Field K] [Field L]
  [Algebra F K] [Algebra F L] [Algebra K L] [IsScalarTower F K L]

/-- Unequal index version of Signed.cmDefectOfMem. -/
theorem curve_chart_count [Finite ι] [Finite β] {x : ι → L} {y : β → L}
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (hmem : ∀ i, x i ∈ IntermediateField.adjoin K (Set.range y)) :
    Nat.card ι ≤ Nat.card β + 1 := by
  let E := IntermediateField.adjoin K (Set.range y)
  let v : β → E := fun i => ⟨y i, IntermediateField.subset_adjoin K _ (Set.mem_range_self i)⟩
  have he : (IntermediateField.adjoin K (Set.range v)).map E.val = E := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    rfl
  let _ : Algebra.IsAlgebraic (Algebra.adjoin K (Set.range v)) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : L) ∈ (IntermediateField.adjoin K (Set.range v)).map E.val :=
      by rw [he]; exact a.property
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := E.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin K (Set.range v))
  let z : ι → E := fun i => ⟨x i, hmem i⟩
  have hz : AlgebraicIndependent F z :=
    AlgebraicIndependent.of_comp (x := z) (E.val.restrictScalars F) hx
  have hf : Algebra.trdeg K E < ℵ₀ :=
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range v)).trans_lt
      (Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_range v).to_subtype)
  have bound := hz.lift_cardinalMk_le_trdeg
  rw [← trdeg_add_eq F K (A := E)] at bound
  have hkf : Algebra.trdeg F K < ℵ₀ := hk.trans_lt (by simp)
  have hfin : Algebra.trdeg F K + Algebra.trdeg K E < ℵ₀ := add_lt_aleph0 hkf hf
  have result := Cardinal.toNat_le_toNat bound (Cardinal.lift_lt_aleph0.mpr hfin)
  rw [Cardinal.toNat_lift, Cardinal.toNat_lift, Cardinal.toNat_add hkf hf, add_comm] at result
  have hlow : Nat.card ι ≤ (Algebra.trdeg K E).toNat + 1 := result.trans (Nat.add_le_add_left (by simpa using Cardinal.toNat_le_toNat hk (by simp)) _)


  have hu := Cardinal.toNat_le_toNat
    (Algebra.IsAlgebraic.trdeg_le_cardinalMk K (Set.range v))
    (Cardinal.mk_lt_aleph0_iff.mpr (Set.finite_range v).to_subtype)
  have hs : Nat.card (Set.range v) ≤ Nat.card β :=
    Nat.card_le_card_of_surjective (Set.rangeFactorization v) Set.rangeFactorization_surjective
  exact hlow.trans (Nat.add_le_add_right (hu.trans hs) 1)

variable [Fintype ι]

/-- In a graph chart with row-reduced constraints, each pivot row is
the prescribed right side minus the free rows with function-field
coefficients. The chart indices may depend on the block. -/
theorem curve_chart_incidence (r a s : ι → ℕ)
    (hs : ∀ j, s j ≤ r j)
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (free : ∀ j, Fin (r j - s j) → Fin (r j))
    (hrows : ∀ j (p : Fin (r j)) (q : Fin (a j - r j)),
      ∃ (b : K) (w : Fin (r j - s j) → K),
        x ⟨j, p, q⟩ = algebraMap K L b +
          ∑ t, algebraMap K L (w t) * x ⟨j, free j t, q⟩) :
    DominantCurveIncidence r a s := by
  let y : (Σ j, Fin (r j - s j) × Fin (a j - r j)) → L :=
    fun z => x ⟨z.1, free z.1 z.2.1, z.2.2⟩
  let E := IntermediateField.adjoin K (Set.range y)
  have hm : ∀ z, x z ∈ E := by
    rintro ⟨j, p, q⟩
    obtain ⟨b, w, he⟩ := hrows j p q
    rw [he]
    apply E.add_mem (E.algebraMap_mem b)
    apply sum_mem
    intro t _
    apply E.mul_mem (E.algebraMap_mem (w t))
    exact IntermediateField.subset_adjoin K _ ⟨⟨j, t, q⟩, rfl⟩
  refine ⟨hs, _, le_rfl, ?_⟩
  simpa only [Nat.card_eq_fintype_card, Fintype.card_sigma, Fintype.card_prod,
    Fintype.card_fin] using curve_chart_count (y := y) hx hk hm

/-- Plane membership gives the actual equations in a graph chart.
The normalized rows have a unit pivot and negative free coordinates. -/
theorem curve_graph_rows {p q : Type*} [Fintype p] [DecidableEq p]
    (x : p → q → L) (P : Submodule L ((p ⊕ q) → L))
    (hP : ∀ z ∈ P, ∀ j, z (.inr j) = ∑ t, z (.inl t) * x t j)
    (i : p) (w : p → K) (b : q → K)
    (hrow : (fun t => Sum.elim
      (fun j => ((Pi.single i (1 : L) : p → L)) j - algebraMap K L (w j))
      (fun j => algebraMap K L (b j)) t) ∈ P)
    :
    ∀ j, x i j = algebraMap K L (b j) + ∑ t, algebraMap K L (w t) * x t j := by
  intro j
  have he := hP _ hrow j
  simp only [Sum.elim_inr, Sum.elim_inl, sub_mul, Finset.sum_sub_distrib] at he
  have hu : (∑ t, (Pi.single i (1 : L) : p → L) t * x t j) = x i j := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ h
      simp [h]
    · simp
  rw [hu] at he
  exact (eq_sub_iff_add_eq.mp he).symm

/-- Function-field pivot rows in a graph chart, with arbitrary
complement indices. Membership forces the reconstruction equations. -/
theorem curve_graph_incidence (r a s : ι → ℕ)
    (hs : ∀ j, s j ≤ r j)
    (x : (Σ j, Fin (r j) × Fin (a j - r j)) → L)
    (hx : AlgebraicIndependent F x) (hk : Algebra.trdeg F K ≤ 1)
    (free : ∀ j, Fin (r j - s j) → Fin (r j))
    (U : ∀ j, Submodule L ((Fin (r j) ⊕ Fin (a j - r j)) → L))
    (hgraph : ∀ j z, z ∈ U j → ∀ q, z (.inr q) =
      ∑ t, z (.inl t) * x ⟨j, t, q⟩)
    (hbase : ∀ j (p : Fin (r j)), ∃ (b : Fin (a j - r j) → K)
        (w : Fin (r j - s j) → K),
        (Sum.elim (fun t => (Pi.single p (1 : L) : Fin (r j) → L) t -
          ∑ l, algebraMap K L (w l) * (Pi.single (free j l) (1 : L) : Fin (r j) → L) t)
          (fun q => algebraMap K L (b q))) ∈ U j) :
    DominantCurveIncidence r a s := by
  apply curve_chart_incidence r a s hs x hx hk free
  intro j p q
  obtain ⟨b, w, hb⟩ := hbase j p
  refine ⟨b q, w, ?_⟩
  have he := hgraph j _ hb q
  simp only [Sum.elim_inr, Sum.elim_inl, sub_mul, Finset.sum_sub_distrib,
    Finset.sum_mul] at he
  have heval (i : Fin (r j)) :
      (∑ t, (Pi.single i (1 : L) : Fin (r j) → L) t * x ⟨j, t, q⟩) = x ⟨j, i, q⟩ := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro t _ h
      simp [h]
    · simp
  rw [heval, Finset.sum_comm] at he
  simp only [mul_assoc, ← Finset.mul_sum, heval] at he
  exact (eq_sub_iff_add_eq.mp he).symm

end Q484.Curve


