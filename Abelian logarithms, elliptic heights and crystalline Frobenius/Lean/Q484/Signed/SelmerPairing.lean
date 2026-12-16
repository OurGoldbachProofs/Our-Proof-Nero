import Q484.Signed.SelmerControl
import Q484.Signed.SelmerCoinvariants
import Q484.Signed.CharacterTarget

namespace Q484.Signed

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

/- Lines 3663–3678. B is the signed Selmer subgroup in the cochain
   quotient, X the action of γ−1 on B. The local Tate compatibility
   and Γ-invariance input locates the restricted cochain in the
   image of the actual kernel. The target is ℚ/ℤ. -/
theorem selmer_pairing_coinvariants {G M R V J : Type*}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [CommRing R] [AddCommGroup J] [Module (PowerSeries R) J] [AddCommGroup V] [Module R V]
    (N : Subgroup G) [N.Normal] (prime : ℕ)
    (hp : ∀ x : M, (∀ n : N, (n : G) • x = x) → prime • x = 0 → x = 0)
    (ht : ∀ x : M, ∃ k : ℕ, prime ^ k • x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (B : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (X : B →+ B)
    (hc : ∀ c : G → M, QuotientAddGroup.mk c ∈ S →
      ∀ g h, c (g * h) = c g + g • c h)
    (col : J →ₗ[PowerSeries R] PowerSeries R) (sharp : Bool)
    (pair : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → J → V →ₗ[R] R)
    (gen : V) (p a : R)
    (P₀ P₁ : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → J → R)
    (h₀ : ∀ c h j, P₀ c h j = (p - 1) * pair c h j gen)
    (h₁ : ∀ c h j, P₁ c h j = (a - 2) * pair c h j gen)
    (hu : IsUnit (p - (a - 1) ^ 2)) (hw : IsUnit (2 - a))
    (evaluate : ∀ c : G → M, QuotientAddGroup.mk c ∈ S → R →ₗ[R] R)
    (specialize : ∀ c h j, evaluate c h (PowerSeries.constantCoeff (col j)) =
      if sharp then -a * P₁ c h j + P₀ c h j else -P₁ c h j)
    (hgen : ∀ x : V, x ∈ Submodule.span R {gen})
    (compat : ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
      (∀ j : LinearMap.ker col, ∀ x, pair c h j.val x = 0) →
        QuotientAddGroup.mk (fun n : N => c n) ∈ X.ker.map B.subtype) :
    ∃ i : S →+ X.ker, Function.Injective i ∧
      Function.Surjective ((selmerDual (AddCircle (1 : ℚ)) i).comp
        (selmerCoinvariants (AddCircle (1 : ℚ)) X).toAddMonoidHom) ∧
      ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
        (i ⟨QuotientAddGroup.mk c, h⟩).val.val =
          QuotientAddGroup.mk (fun n : N => c n) := by
  have hlocal (c : G → M) (h : QuotientAddGroup.mk c ∈ S) :
      QuotientAddGroup.mk (fun n : N => c n) ∈ X.ker.map B.subtype := by
    apply compat c h
    intro j x
    have hs := (specialize c h j.val).symm.trans
      (show evaluate c h (PowerSeries.constantCoeff (col j.val)) = 0 by
        rw [show col j.val = 0 from j.property, map_zero, map_zero])
    refine signed_local_annihilation (pair c h j.val) gen p a (P₀ c h j.val)
      (P₁ c h j.val) (h₀ c h j.val) (h₁ c h j.val) hu hw ?_ x (hgen x)
    split at hs
    · exact Or.inl hs
    · exact Or.inr hs
  obtain ⟨r, hr, he⟩ := signed_selmer_restriction N (primary_invariants_zero N prime hp ht)
    S (X.ker.map B.subtype) hc hlocal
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
