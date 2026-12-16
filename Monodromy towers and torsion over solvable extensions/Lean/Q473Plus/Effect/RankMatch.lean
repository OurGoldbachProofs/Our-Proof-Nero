import Q473Plus.Effect.DiscreteMatch

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module

theorem finite_coords {X : Type*} [AddCommGroup X] [Module ℚ X]
    (L : AddSubgroup X) [Module.Finite ℤ L] {n : ℕ} (hn : finrank ℤ L = n) :
    Nonempty ((Fin n → ℤ) ≃+ L) := by
  have : Module.IsTorsionFree ℤ L := by
    apply Module.isTorsionFree_iff_smul_eq_zero.mpr
    intro a y hy
    have hu : a • y.val = (0 : X) := congrArg Subtype.val hy
    rw [← Int.cast_smul_eq_zsmul ℚ] at hu
    rcases smul_eq_zero.mp hu with h | h
    · left
      exact_mod_cast h
    · exact Or.inr (Subtype.ext h)
  have : Module.Free ℤ L := Module.free_of_finite_type_torsion_free'
  exact ⟨(Module.finBasisOfFinrankEq ℤ L hn).equivFun.symm.toAddEquiv⟩

variable {V Y W : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {i P : ℕ}

theorem marked_from_rank (L : AddSubgroup V) [Module.Finite ℤ L] (r : ℝ)
    (proper : ∃ x ∈ L, x ∉ shortSpan L r)
    (one : V) (hl : one ∈ L) (hs : one ∈ shortSpan L r)
    (Z : L → V × V →+ V × V)
    (stable : ∀ z, ∀ x ∈ L.prod L, Z z x ∈ L.prod L)
    (entry : ∀ z : L, (Z z (0,one)).1 = z.val)
    [Module.Finite ℤ (L.prod L)]
    [Module.Finite ℤ (L.prod L ⊓
      ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup : AddSubgroup (V × V))]
    (rank : finrank ℤ (L.prod L ⊓
      ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup : AddSubgroup (V × V)) = 2*i)
    (embed : (Fin 4 → V) →+ W) (norm : ∀ x, energy x = ‖embed x‖ ^ 2)
    [FiniteDimensional ℝ W]
    (disc : DiscreteTopology (embed '' (fourIntegral L : Set (Fin 4 → V))))
    (point : L → PolarPrime P → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime P, point z s = point z t →
      ∃ f : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
        (∀ x, f x ∈ fourIntegral L ↔ x ∈ fourIntegral L) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (Z z)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (Z z)) x)) :
    Nonempty (MarkedIntersections Y L i P r) := by
  obtain ⟨a⟩ := finite_coords (L.prod L) rfl
  obtain ⟨b⟩ := finite_coords _ rank
  have dim : finrank ℤ (FourLattice i) = 4*i := by
    rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin]
    omega
  exact marked_from_discrete L r proper one hl hs Z stable entry a b
    (Module.finBasisOfFinrankEq ℤ (FourLattice i) dim) embed norm disc point polar

end Q473Plus.Effect.Coleman
