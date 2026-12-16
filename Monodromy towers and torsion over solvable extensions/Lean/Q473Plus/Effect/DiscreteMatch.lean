import Q473Plus.Effect.ShearCoordinates
import Q473Plus.Effect.ShortSpanMatch
import Q473Plus.Effect.IndependentLattice

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module

variable {V Y W : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {i n P : ℕ}

theorem marked_from_discrete (L : AddSubgroup V) [Module.Finite ℤ L] (r : ℝ)
    (proper : ∃ x ∈ L, x ∉ shortSpan L r)
    (one : V) (hl : one ∈ L) (hs : one ∈ shortSpan L r)
    (Z : L → V × V →+ V × V)
    (stable : ∀ z, ∀ x ∈ L.prod L, Z z x ∈ L.prod L)
    (entry : ∀ z : L, (Z z (0,one)).1 = z.val)
    (a : (Fin n → ℤ) ≃+ (L.prod L))
    (b : (Fin (2*i) → ℤ) ≃+ (L.prod L ⊓
      ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup : AddSubgroup (V × V)))
    (c : Basis (Fin (4*i)) ℤ (FourLattice i))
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
  refine marked_from_short_span L r proper one hl hs Z stable entry a b c embed norm ?_ point polar
  intro β hb eb
  let v := pack.toLinearMap.toAddMonoidHom.comp (β.prodMap β)
  have hf : Function.Injective (embed.comp v) := by
    intro x y he
    have hu : energy (v (x-y)) = 0 := by
      change embed (v x) = embed (v y) at he
      rw [norm, map_sub, map_sub, he, sub_self, norm_zero, zero_pow (by decide : 2 ≠ 0)]
    have hv : v (x-y) = 0 := by
      funext j
      have hj := (Finset.sum_eq_zero_iff_of_nonneg
        (s := Finset.univ) (f := fun k => ‖v (x-y) k‖ ^ 2)
        (fun _ _ => sq_nonneg _)).mp hu j (Finset.mem_univ _)
      simpa using hj
    rw [map_sub] at hv
    have hpair : (β x.1,β x.2) = (β y.1,β y.2) := pack.injective (sub_eq_zero.mp hv)
    exact Prod.ext (hb (congrArg Prod.fst hpair)) (hb (congrArg Prod.snd hpair))
  have hd : DiscreteTopology (LinearMap.range (embed.comp v).toIntLinearMap) := by
    let U := embed '' (fourIntegral L : Set (Fin 4 → V))
    let M := LinearMap.range (embed.comp v).toIntLinearMap
    have sub : (M : Set W) ⊆ U := by
      rintro _ ⟨x,rfl⟩
      refine ⟨v x,(pack_mem L _).mpr ?_,rfl⟩
      exact ⟨((eb _).mpr ⟨x.1,rfl⟩).1,((eb _).mpr ⟨x.2,rfl⟩).1⟩
    exact DiscreteTopology.of_subset disc sub
  exact independent_discrete c (embed.comp v) hf

end Q473Plus.Effect.Coleman

