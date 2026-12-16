import Q484.Signed.SelmerPairing

namespace Q484.Signed

local instance : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩

section
variable {G M : Type*} [Group G] [AddCommGroup M] [DistribMulAction G M]

def signedConj (N : Subgroup G) [N.Normal] (γ : G) (n : N) : N :=
  ⟨γ⁻¹ * n * γ, by simpa using Subgroup.Normal.conj_mem (n : G) n.property γ⁻¹⟩

theorem signed_cocycle_difference (c : G → M)
    (hc : ∀ g h, c (g * h) = c g + g • c h) (γ n : G) :
    γ • c (γ⁻¹ * n * γ) - c n = n • c γ - c γ := by
  have he := hc γ (γ⁻¹ * n * γ)
  rw [← mul_assoc γ, ← mul_assoc γ, mul_inv_cancel, one_mul, hc n γ] at he
  exact sub_eq_sub_iff_add_eq_add.mpr (by
    rw [add_comm _ (c γ), ← he, add_comm])

theorem signed_conjugation_coboundary (N : Subgroup G) [N.Normal] (γ : G)
    (c : G → M) (hc : ∀ g h, c (g * h) = c g + g • c h) :
    (fun n : N => γ • c (signedConj N γ n) - c n) =
      signedCoboundary N M (c γ) := by
  funext n
  exact signed_cocycle_difference c hc γ n

end

/- Lines 3665–3678. The Γ action on B is given on cochain representatives.
   Local Tate compatibility is needed only for membership in B. -/
theorem selmer_gamma_coinvariants {G M R V J : Type*}
    [Group G] [AddCommGroup M] [DistribMulAction G M]
    [CommRing R] [AddCommGroup J] [Module (PowerSeries R) J] [AddCommGroup V] [Module R V]
    (N : Subgroup G) [N.Normal] (prime : ℕ)
    (hp : ∀ x : M, (∀ n : N, (n : G) • x = x) → prime • x = 0 → x = 0)
    (ht : ∀ x : M, ∃ k : ℕ, prime ^ k • x = 0)
    (S : AddSubgroup ((G → M) ⧸ (signedCoboundary G M).range))
    (B : AddSubgroup ((N → M) ⧸ (signedCoboundary N M).range))
    (X : B →+ B) (γ : G)
    (hX : ∀ (b : N → M) (hb : QuotientAddGroup.mk b ∈ B),
      (X ⟨QuotientAddGroup.mk b, hb⟩).val =
        QuotientAddGroup.mk (fun n : N => γ • b (signedConj N γ n) - b n))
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
        QuotientAddGroup.mk (fun n : N => c n) ∈ B) :
    ∃ i : S →+ X.ker, Function.Injective i ∧
      Function.Surjective ((selmerDual (AddCircle (1 : ℚ)) i).comp
        (selmerCoinvariants (AddCircle (1 : ℚ)) X).toAddMonoidHom) ∧
      ∀ (c : G → M) (h : QuotientAddGroup.mk c ∈ S),
        (i ⟨QuotientAddGroup.mk c, h⟩).val.val =
          QuotientAddGroup.mk (fun n : N => c n) := by
  refine selmer_pairing_coinvariants N prime hp ht S B X hc col sharp pair gen p a
    P₀ P₁ h₀ h₁ hu hw evaluate specialize hgen ?_
  intro c h hz
  have hb := compat c h hz
  refine ⟨⟨_, hb⟩, ?_, rfl⟩
  apply AddMonoidHom.mem_ker.mpr
  apply Subtype.ext
  rw [hX]
  exact (QuotientAddGroup.eq_zero_iff _).mpr
    ⟨c γ, (signed_conjugation_coboundary N γ c (hc c h)).symm⟩

end Q484.Signed
