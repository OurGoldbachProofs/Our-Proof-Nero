import Q473Plus.Effect.ShearCoordinates
import Q473Plus.Effect.CoordinateMatch
import Q473Plus.Effect.EuclideanGram

namespace Q473Plus.Effect.Coleman
open Q473.Polar Module

variable {V Y W : Type*} [NormedAddCommGroup V] [NormedSpace ℚ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W] {i n P : ℕ}

theorem marked_from_short_span (L : AddSubgroup V) [Module.Finite ℤ L] (r : ℝ)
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
    (indep : ∀ β : (Fin (2*i) → ℤ) →+ V × V, Function.Injective β →
      (∀ x, x ∈ L.prod L ⊓ ((shortSpan L r).prod (shortSpan L r)).toAddSubgroup ↔
        ∃ u, β u = x) →
      LinearIndependent ℝ (fun j => embed (pack ((β.prodMap β) (c j)))))
    (point : L → PolarPrime P → Y)
    (polar : ∀ z : L, ∀ s t : PolarPrime P, point z s = point z t →
      ∃ f : (Fin 4 → V) ≃ₗ[ℚ] (Fin 4 → V),
        (∀ x, f x ∈ fourIntegral L ↔ x ∈ fourIntegral L) ∧
        ∀ x, energy (reblock (polarT t.prime.ne_zero t.a t.c (Z z)) (f x)) =
          energy (reblock (polarT s.prime.ne_zero s.a s.c (Z z)) x)) :
    Nonempty (MarkedIntersections Y L i P r) := by
  obtain ⟨z,D,α,β,ha,hb,ea,eb,hj,hz⟩ := shear_coordinates L (shortSpan L r)
    proper one hl hs Z stable entry a b
  let v := pack.toLinearMap.toAddMonoidHom.comp (β.prodMap β)
  obtain ⟨G,hG,metric⟩ := euclidean_gram c (embed.comp v) (indep β hb eb) v (fun x => norm _)
  exact marked_of_coordinates D L r (point z) (Z z) (stable z) α β ha hb ea eb hj hz
    c G hG metric (polar z)

end Q473Plus.Effect.Coleman
