import Q473Plus.Effect.PairRank

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module

variable {V Y W : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {i P : ℕ}

theorem marked_from_gap [FiniteDimensional ℚ V] (L : AddSubgroup V) [Module.Finite ℤ L]
    (r t : ℝ) (minima : MinimaRanks L i r t) (lt : i < finrank ℤ L)
    (one : V) (hl : one ∈ L) (hp : 1 ≤ P) (gap : (P : ℝ)^2 * max r ‖one‖ < t)
    (Z : L → V × V →+ V × V)
    (stable : ∀ z, ∀ x ∈ L.prod L, Z z x ∈ L.prod L)
    (entry : ∀ z : L, (Z z (0,one)).1 = z.val)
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
  have hp' : (1 : ℝ) ≤ (P : ℝ)^2 := one_le_pow₀ (by exact_mod_cast hp)
  have hrt : r < t := lt_of_le_of_lt ((le_max_left _ _).trans
    (le_mul_of_one_le_left ((norm_nonneg one).trans (le_max_right r _)) hp')) gap
  have hs := minima.distinguished_mem hl hp' gap
  have proper : ∃ x ∈ L, x ∉ shortSpan L r := by
    by_contra! h
    have le := Submodule.finrank_mono (Submodule.span_le.mpr
      (show (L : Set V) ⊆ shortSpan L r from fun x hx => h x hx))
    rw [lattice_span_rank, minima.finrank_shortSpan hrt] at le
    exact lt.not_ge le
  let O := L ⊓ (shortSpan L r).toAddSubgroup
  let j := O.subtype.codRestrict L (fun x => x.property.1)
  have : Module.Finite ℤ O := Module.Finite.of_injective j.toIntLinearMap
    (fun x y h => Subtype.ext (congrArg (fun v : L => v.val) h))
  let prod : (L.prod L) ≃+ L × L :=
    { toFun := fun x => (⟨x.val.1,x.property.1⟩,⟨x.val.2,x.property.2⟩)
      invFun := fun y => ⟨(y.1.val,y.2.val),y.1.property,y.2.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl }
  have : Module.Finite ℤ (L.prod L) := Module.Finite.equiv prod.symm.toIntLinearEquiv
  have : Module.Finite ℤ (L.prod L ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup :
      AddSubgroup (V × V)) := Module.Finite.equiv (shortPair L (shortSpan L r)).symm.toIntLinearEquiv
  have rank := pair_rank L r
  rw [minima.finrank_shortSpan hrt] at rank
  exact marked_from_rank L r proper one hl hs Z stable entry rank embed norm disc point polar

end Q473Plus.Effect.Coleman

