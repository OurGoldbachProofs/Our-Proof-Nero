import Q484.Signed.Restriction
import Q484.Signed.Specialization
import Q484.Signed.SelmerDual

namespace Q484.Signed

/-- The local condition at p is tested on every element of the Coleman
kernel. The 'local' input expresses Tate compatibility and the conditions
away from p. Divisibility of the character group target gives extension. -/
theorem selmer_restriction_dual {G M D R V J : Type*}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [AddCommGroup D] [DivisibleBy D ℤ] [CommRing R] [AddCommGroup V] [Module R V]
    (N : Subgroup G) [N.Normal] (prime : ℕ)
    (hp : ∀ x : M, (∀ n : N, (n : G) • x = x) → prime • x = 0 → x = 0)
    (ht : ∀ x : M, ∃ k : ℕ, prime ^ k • x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (T : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (hc : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ g h, c (g * h) = c g + g • c h)
    (pair : J → V →ₗ[R] R) (gen : V) (p a : R) (P₀ P₁ : J → R)
    (h₀ : ∀ j, P₀ j = (p - 1) * pair j gen) (h₁ : ∀ j, P₁ j = (a - 2) * pair j gen)
    (hu : IsUnit (p - (a - 1) ^ 2)) (hw : IsUnit (2 - a))
    (hker : ∀ j, -a * P₁ j + P₀ j = 0 ∨ -P₁ j = 0)
    (hgen : ∀ x : V, x ∈ Submodule.span R {gen})
    (compat : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      (∀ j x, pair j x = 0) → QuotientAddGroup.mk (fun n : N => c n) ∈ T) :
    ∃ r : S →+ T, Function.Injective r ∧ Function.Surjective (selmerDual D r) ∧
      ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
        (r ⟨QuotientAddGroup.mk c, h⟩ : (N → M) ⧸ (signedCoboundary N M).range) =
          QuotientAddGroup.mk (fun n : N => c n) := by
  have hz (j : J) (x : V) : pair j x = 0 :=
    signed_local_annihilation (pair j) gen p a (P₀ j) (P₁ j) (h₀ j) (h₁ j) hu hw
      (hker j) x (hgen x)
  obtain ⟨r,hr,he⟩ := signed_selmer_restriction N (primary_invariants_zero N prime hp ht)
    S T hc (fun c h => compat c h hz)
  exact ⟨r, hr, selmerDual_surjective D r hr, he⟩

end Q484.Signed
