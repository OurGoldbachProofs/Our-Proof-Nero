import Q484.Signed.SelmerControl
import Q484.Signed.SelmerCoinvariants
import Q484.Signed.CharacterTarget

namespace Q484.Signed

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

/- Lines 3663–3678. B is the signed Selmer subgroup in the cochain
   quotient, X the action of γ−1 on B. The local Tate compatibility
   and Γ-invariance input locates the restricted cochain in the
   image of the actual kernel. The target is ℚ/ℤ. -/
theorem selmer_actual_coinvariants {G M R V J : Type*}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [CommRing R] [AddCommGroup V] [Module R V]
    (N : Subgroup G) [N.Normal] (prime : ℕ)
    (hp : ∀ x : M, (∀ n : N, (n : G) • x = x) → prime • x = 0 → x = 0)
    (ht : ∀ x : M, ∃ k : ℕ, prime ^ k • x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (B : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (X : B →+ B)
    (hc : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ g h, c (g * h) = c g + g • c h)
    (pair : J → V →ₗ[R] R) (gen : V) (p a : R) (P₀ P₁ : J → R)
    (h₀ : ∀ j, P₀ j = (p - 1) * pair j gen) (h₁ : ∀ j, P₁ j = (a - 2) * pair j gen)
    (hu : IsUnit (p - (a - 1) ^ 2)) (hw : IsUnit (2 - a))
    (hker : ∀ j, -a * P₁ j + P₀ j = 0 ∨ -P₁ j = 0)
    (hgen : ∀ x : V, x ∈ Submodule.span R {gen})
    (compat : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      (∀ j x, pair j x = 0) → QuotientAddGroup.mk (fun n : N => c n) ∈
        X.ker.map B.subtype) :
    ∃ i : S →+ X.ker, Function.Injective i ∧
      Function.Surjective ((selmerDual (AddCircle (1 : ℚ)) i).comp
        (selmerCoinvariants (AddCircle (1 : ℚ)) X).toAddMonoidHom) ∧
      ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
        (i ⟨QuotientAddGroup.mk c, h⟩).val.val =
          QuotientAddGroup.mk (fun n : N => c n) := by
  obtain ⟨r, hr, _, he⟩ := selmer_restriction_dual (D := AddCircle (1 : ℚ))
    N prime hp ht S (X.ker.map B.subtype) hc pair gen p a P₀ P₁ h₀ h₁ hu hw hker hgen compat
  let j : X.ker →+ X.ker.map B.subtype :=
    (B.subtype.comp X.ker.subtype).codRestrict _ (fun x => ⟨x.val, x.property, rfl⟩)
  have hj : Function.Bijective j := by
    constructor
    · intro x y h
      exact Subtype.ext (Subtype.ext (congrArg (fun t : X.ker.map B.subtype => t.val) h))
    · rintro ⟨_, b, hb, rfl⟩
      exact ⟨⟨b, hb⟩, rfl⟩
  let e := AddEquiv.ofBijective j hj
  let i := e.symm.toAddMonoidHom.comp r
  have hi : Function.Injective i := e.symm.injective.comp hr
  refine ⟨i, hi, selmerCoinvariants_surjective _ X i hi, ?_⟩
  intro c h
  exact (congrArg (fun x => x.val) (e.apply_symm_apply (r ⟨_, h⟩))).trans (he c h)

end Q484.Signed
