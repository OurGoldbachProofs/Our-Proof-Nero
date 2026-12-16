import Q484.Curve.AllCommonOrders

namespace Q484.Curve
open Module MvPolynomial
open scoped Classical
noncomputable section
variable {k K σ ρ ι X : Type*} [Field k] [CharZero k] [Field K] [Algebra k K]
    [Fintype ρ] [Fintype ι]

/-- Canonical sections with the prescribed effective divisor removed. -/
def canonicalMinus (G : Submodule k (PowerSeries k))
    (jet : X → G →ₗ[k] PowerSeries k) (D : X → ℕ) : Submodule k (PowerSeries k) where
  carrier := {u | ∃ hu : u ∈ G, ∀ x i, i < D x → PowerSeries.coeff i (jet x ⟨u,hu⟩) = 0}
  zero_mem' := by
    refine ⟨G.zero_mem, fun x i _ => ?_⟩
    change PowerSeries.coeff i (jet x 0) = 0
    simp
  add_mem' := by
    rintro a b ⟨ha,ea⟩ ⟨hb,eb⟩
    refine ⟨G.add_mem ha hb, fun x i hi => ?_⟩
    change PowerSeries.coeff i (jet x (⟨a,ha⟩ + ⟨b,hb⟩)) = 0
    rw [map_add, map_add, ea x i hi, eb x i hi, add_zero]
  smul_mem' := by
    rintro r a ⟨ha,ea⟩
    refine ⟨G.smul_mem r ha, fun x i hi => ?_⟩
    change PowerSeries.coeff i (jet x (r • (⟨a,ha⟩ : G))) = 0
    rw [map_smul, map_smul, ea x i hi, smul_zero]

/-- Expand at a point where some pulled-back differential is nonzero.
Only functions with poles away from this point are expanded.
The common divisor and its support are constructed in the proof. -/
theorem canonical_orders (M : Matrix ρ ι (MvPolynomial σ k))
    {t : σ → K} (ht : AlgebraicIndependent k t)
    (V : Submodule k (ρ → k))
    (fixedSpace : V = ⨅ y : σ → k,
      ⨅ (_ : finrank k (columnsAt M y) = finrank K (columnsAt M t)), columnsAt M y)
    (small : finrank K (columnsAt M t) < Fintype.card ρ)
    (G : Submodule k (PowerSeries k)) [FiniteDimensional k G]
    (jet : X → G →ₗ[k] PowerSeries k) (faithful : ∀ x, Function.Injective (jet x))
    (finiteZeros : ∀ w : G, w ≠ 0 → {x | PowerSeries.coeff 0 (jet x w) = 0}.Finite)
    (o : X) (atOrigin : ∀ w : G, jet o w = w.val)
    (sections : ∀ (D : X → ℕ) (s : Finset X), D o = 0 → (∀ x, x ∈ s ↔ D x ≠ 0) →
      ∃ F : Submodule k (PowerSeries k), FiniteDimensional k F ∧
        (∀ u ∈ canonicalMinus G jet D, ∀ f ∈ F, u*f ∈ G) ∧
        finrank k F + finrank k G =
          (∑ x ∈ s, D x) + 1 + finrank k (canonicalMinus G jet D))
    (pull : Module.Dual k ((ρ → k) ⧸ V) →ₗ[k] G) (inj : Function.Injective pull)
    (ordinary : ∃ l, PowerSeries.coeff 0 (pull l).val ≠ 0)
    (points : Set X) (c : X → ℕ → ρ → k) (constant : ∀ x ∈ points, c x 0 = 0)
    (deriv : ∀ x ∈ points, ∀ l n, PowerSeries.coeff n (jet x (pull l)) =
      l (V.mkQ (differentialCoeffs (c x) n))) :
    ∃ D : X → ℕ, {x | D x ≠ 0}.Finite ∧
      (∀ x, (∀ i < D x, ∀ l, PowerSeries.coeff i (jet x (pull l)) = 0) ∧
        ∃ l, PowerSeries.coeff (D x) (jet x (pull l)) ≠ 0) ∧
      (∀ x ∈ points, ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
        (fun n i => algebraMap k K (c x n i))) (D x + 1)) ∧
      (∑' x : points, D x.val) ≤
        2 * finrank k G - 2 * (finrank k (ρ → k) - finrank k V) ∧
      (finrank k G = finrank k (ρ → k) → V = ⊥ → ∀ x ∈ points,
        ExactSeriesOrder (annihilatorIdeal (columnsAt M t)
          (fun n i => algebraMap k K (c x n i))) 1) := by
  have proper : finrank k V < finrank k (ρ → k) := by
    rw [Module.finrank_pi]
    exact (fixed_finrank_le_generic M ht V fixedSpace).trans_lt small
  have dual := (Module.finBasis k ((ρ → k) ⧸ V)).toDualEquiv.finrank_eq
  have q := V.finrank_quotient_add_finrank
  haveI : Nontrivial (Module.Dual k ((ρ → k) ⧸ V)) :=
    Module.finrank_pos_iff.mp (by omega : 0 < finrank k (Module.Dual k ((ρ → k) ⧸ V)))
  obtain ⟨l₀,hl⟩ := exists_ne (0 : Module.Dual k ((ρ → k) ⧸ V))
  have hn : pull l₀ ≠ 0 := fun h => hl (inj (h.trans (map_zero pull).symm))
  have ex (x : X) : ∃ n : ℕ, ∃ l, PowerSeries.coeff n (jet x (pull l)) ≠ 0 := by
    by_contra! h
    apply hn
    apply faithful x
    rw [map_zero]
    ext n
    rw [h n l₀, map_zero]
  let D := fun x => Nat.find (ex x)
  have vanish (x : X) (i : ℕ) (hi : i < D x) (l) :
      PowerSeries.coeff i (jet x (pull l)) = 0 :=
    Classical.byContradiction fun h => Nat.find_min (ex x) hi ⟨l,h⟩
  have fin : {x | D x ≠ 0}.Finite :=
    (finiteZeros _ hn).subset fun x hx => vanish x 0 (Nat.pos_of_ne_zero hx) l₀
  have ho : D o = 0 := by
    by_contra h
    obtain ⟨l,h₀⟩ := ordinary
    exact h₀ (by simpa only [atOrigin] using vanish o 0 (Nat.pos_of_ne_zero h) l)
  obtain ⟨F,hF,mul,rr⟩ := sections D fin.toFinset ho (fun x => fin.mem_toFinset)
  let U := canonicalMinus G jet D
  have inc : U ≤ G := by
    rintro u ⟨hu,_⟩
    exact hu
  haveI : FiniteDimensional k U :=
    FiniteDimensional.of_injective (Submodule.inclusion inc) (Submodule.inclusion_injective _)
  let restriction := (G.subtype.comp pull).codRestrict U
    (fun l => ⟨(pull l).property, fun x i hi => vanish x i hi l⟩)
  have hi : Function.Injective restriction := by
    intro a b h
    have hv := congrArg (fun z : U => z.val) h
    exact inj (Subtype.ext hv)
  have result := all_common_orders M ht V fixedSpace points fin.toFinset c D constant
    (fun x hx => Classical.byContradiction fun h => hx (fin.mem_toFinset.mpr h))
    U F G small inc mul rr restriction hi (fun x => (jet x).comp (Submodule.inclusion inc))
    deriv (fun x _ => vanish x) (fun x _ => Nat.find_spec (ex x))
  refine ⟨D, fin, fun x => ⟨vanish x, Nat.find_spec (ex x)⟩, result.1, ?_, result.2.2.2.2⟩
  simpa using result.2.2.2.1

end
end Q484.Curve
